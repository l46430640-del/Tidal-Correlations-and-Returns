import Tidal.Strip.System

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {ι : Type*} [Fintype ι] {L : α × ℝ → X → ι → ℂ}
  {F : α × ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ}
variable {u : α × ℝ → X → ι → ℂ}

omit [NormedSpace ℂ X] in
theorem relative {f : ℝ × X → ℂ} {r t : ℝ} {x : X} {S : Set ℝ}
    (hf : ContinuousWithinAt f (S ×ˢ ball 0 r) (t,x)) (hx : ‖x‖ < r) :
    ContinuousWithinAt f (S ×ˢ univ) (t,x) := by
  apply hf.mono_of_mem_nhdsWithin
  have ht : ∀ᶠ z in 𝓝[S ×ˢ (univ : Set X)] (t,x), z.2 ∈ ball 0 r :=
    continuousAt_snd.continuousWithinAt.eventually
      (isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hx))
  exact Filter.Eventually.mono ((eventually_mem_nhdsWithin).and ht)
    fun _ h => ⟨h.1.1,h.2⟩

structure Family (B : Band α) (R : Submodule ℝ X) (e : X) (L : α × ℝ → X → ι → ℂ)
    (F : α × ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ)
    (u : α × ℝ → X → ι → ℂ) : Prop where
  fast : ∀ i, Fast B R (fun z x => u z x i)
  time : ∀ᶠ z in (B.space X).l,
    HasDerivWithinAt (fun t => u (z.1.1,t) z.2)
      (L z.1 z.2 * u z.1 z.2 + F z.1 (z.2,u z.1 z.2) (fderiv ℂ (u z.1) z.2 e))
      (B.times z.1.1) z.1.2
  terminal : ∀ᶠ z in (B.space X).l, IsGreatest (B.times z.1.1) z.1.2 → u z.1 z.2 = 0

theorem Family.rapid (q : Family B R e L F u) : Rapid B.scale Prod.snd u :=
  Rapid.vector B.late fun j => (q.fast j).rapid

theorem family_of_solutions {k c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ i in B.base.l, Solution (B.times i) (B.base.size k i/2) R e
      (fun t => L (i,t)) (fun t => F (i,t)) (fun t => factor ι * decay c t)
      (fun t => u (i,t))) : Family B R e L F u := by
  have hh := Scale.lift X (B.fst.tends.eventually h)
  have ht := Scale.lift X B.on_time
  have hx : ∀ᶠ z in (B.space X).l, ‖z.2‖ < B.base.size k z.1.1/2 := by
    filter_upwards [B.scale.small X (k-1),Scale.lift X (B.scale.enlarge k 2)] with z hz he
    change ‖z.2‖ < B.scale.size k z.1 / 2
    linarith
  refine ⟨fun j => ⟨?_,?_⟩,?_,?_⟩
  · filter_upwards [hh,ht,hx] with z hz h₁ h₂
    have hj := hz.joint _ (show (z.1.2,z.2) ∈ B.times z.1.1 ×ˢ ball 0
      (B.base.size k z.1.1/2) from ⟨h₁,mem_ball_zero_iff.mpr h₂⟩)
    exact ⟨relative (continuousWithinAt_pi.mp hj j) h₂,
      differentiableAt_pi.mp (hz.diff _ h₁ _ h₂) j,fun hr => hz.real _ h₁ _ h₂ hr j⟩
  · have hd := tiny_decay (s := B.space X) (fun z => z.1.2) hc
    apply hd.product (B.late.space X) (Bounds.Bounded.const _ (4 * (factor ι / c)))
    filter_upwards [hh,ht,hx] with z hz h₁ h₂
    have hp := (factor_pos ι)
    refine (norm_le_pi_norm (u z.1 z.2) j).trans ((hz.size _ h₁ _ h₂).trans ?_)
    rw [Real.norm_of_nonneg (decay_pos _ _).le,Real.norm_of_nonneg (by positivity :
      0 ≤ 4 * (factor ι / c))]
    have hm := estimate (B.times z.1.1) z.1.2 hc hp.le
    linarith
  · filter_upwards [hh,ht,hx] with z hz h₁ h₂
    exact hz.time _ h₁ _ h₂
  · filter_upwards [hh,hx] with z hz hx' hb
    exact hz.last _ hb _ hx'

/-- One uniform evolution theorem for both comparison intervals
and the infinite terminal half-line. The solution and every fixed
derivative are exponentially small in the absolute time. -/
theorem System.solve [DecidableEq ι] [FiniteDimensional ℂ X]
    (q : System B R L F) (he : ‖e‖ ≤ 1) (hr : e ∈ R) :
    ∃ u, Family B R e L F u := by
  obtain ⟨k,c,hk,hc,h⟩ := q.coefficients
  have hh : ∀ᶠ i in B.base.l, ∃ u, Solution (B.times i) (B.base.size k i/2) R e
      (fun t => L (i,t)) (fun t => F (i,t)) (fun t => factor ι * decay c t) u := by
    filter_upwards [h,B.intervals,envelope B hc (factor_pos ι).le,
      B.base.eventually_le hk] with i hi hi' hε hr'
    rw [Scale.zero] at hr'
    exact hi.solve hi'.some he hr (B.base.pos _ _) hr' (fun _ _ => (decay_pos _ _).le) hε
  obtain ⟨u,hu⟩ := select_eventually hh
  exact ⟨fun z => u z.1 z.2,family_of_solutions hc hu⟩

end
end Tidal.Strip
