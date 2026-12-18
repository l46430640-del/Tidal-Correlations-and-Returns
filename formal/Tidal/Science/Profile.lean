import Tidal.Science.Edge

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Timing
variable {A C x τ g : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}

namespace Law
variable (p : Law x Y D) (b : Logbook A C x) (c : ∀ ε, Logbook A C (Y ε))
include p

/-- The slope of the accumulated mismatch profile gives the statistics
of the pairs added in any macroscopic window, including one across the jump. -/
theorem window {ι : Type*} {l : Filter ι} {e : ι → ℝ} {N M : ι → ℕ} {u v : ℝ}
    (he : Tendsto e l (𝓝[D] 0))
    (hN : Tendsto (fun i => N i/horizon (e i)) l (𝓝 u))
    (hM : Tendsto (fun i => M i/horizon (e i)) l (𝓝 v)) (hu : u < v) :
    Tendsto (fun i => (mistakes b (c (e i)) (M i)-mistakes b (c (e i)) (N i))/
      ((M i:ℝ)-N i)) l (𝓝 ((Crossover.scaled v-Crossover.scaled u)/(v-u))) := by
  simp only [mistakes_eq]
  exact p.toTrack.window he hN hM hu

/-- Even windows negligible compared with the agreement length detect
the change if they start at the first unequal pair and dominate its
logarithmic uncertainty. -/
theorem fresh_limit {ι : Type*} {l : Filter ι} {e : ι → ℝ} {w : ι → ℕ}
    (he : Tendsto e l (𝓝[D] 0))
    (hw : Tendsto (fun i => w i/log (horizon (e i))) l atTop) :
    Tendsto (fun i => let j := first b (c (e i))
      (mistakes b (c (e i)) (j+w i)-mistakes b (c (e i)) j)/w i) l (𝓝 (1/2)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨K,hK,hf⟩ := Boundary.fresh p.toTrack (half_pos hδ)
  obtain ⟨_,_,hg⟩ := p.locate
  have hr := he.mono_right (nhdsWithin_mono _ p.positive)
  filter_upwards [he.eventually hf,he.eventually hg,hw.eventually (eventually_ge_atTop (2*K)),
    (m_top.comp hr).eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp (horizon_top.comp hr)).eventually (eventually_gt_atTop (max 0 (log h)))]
    with i hv hi ho hm ht
  change 0 < m (e i) at hm
  change max 0 (log h) < log (horizon (e i)) at ht
  rw [le_div_iff₀ (lt_of_le_of_lt (le_max_left _ _) ht)] at ho
  have hl : log (m (e i)) ≤ 2*log (horizon (e i)) := by
    have hh := (le_max_right _ _).trans ht.le
    rw [horizon,log_div (ne_of_gt hm) hpos.ne'] at hh ⊢
    linarith
  let j := gap x (Y (e i))
  have ha : K*log (m (e i)) ≤ ((j+w i:ℕ):ℝ)-j := by
    push_cast
    linarith only [ho,mul_le_mul_of_nonneg_left hl hK.le]
  have hb := hv _ ha
  rw [Nat.cast_add,add_sub_cancel_left] at hb
  have hz : count x (Y (e i)) j = 0 := by
    obtain ⟨hn,hp⟩ := Boundary.paid hi.2 j
    exact le_antisymm (hp.trans (by simp [j])) hn
  unfold j at hz
  simp only [Letter.first_eq,mistakes_eq,hz,sub_zero,Real.dist_eq]
  exact hb.trans_lt (half_lt_self hδ)

theorem quarter :
    Tendsto (fun ε => unequal b (c ε) (2*first b (c ε))) (𝓝[D] 0) (𝓝 (1/4)) := by
  have ht : Tendsto (fun ε => ((2*first b (c ε):ℕ):ℝ)/horizon ε) (𝓝[D] 0) (𝓝 2) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,mul_one] using
      (p.lifetime b c).const_mul 2
  simp only [unequal_eq]
  convert p.toTrack.running tendsto_id ht (by norm_num) using 2
  all_goals norm_num [max_def]

/-- At the critical exponent even the *number* of wrong bits is at
most logarithmic in the record length. -/
theorem critical (A C : ℝ) (hg : 0 < g) (hτ : 0 < τ) (r : Instrument) :
    ∃ K > 0, ∀ᶠ L in allowed 1 D,
      ∀ (b : Logbook A C x) (c : Logbook A C (Y (amplitude 1 L))),
        (r = .proper → b.start.G ≤ g ∧ c.start.G ≤ g) →
        |(b.visible τ L r:ℝ)-first b c| ≤ K*log (sL L) ∧
        |(c.visible τ L r:ℝ)-first b c| ≤ K*log (sL L) ∧
        mistakes b c (paired b c τ L r) ≤ K*log (sL L) := by
  obtain ⟨K,hK,L₀,he⟩ := p.edge A C hg hτ r one_pos 0
  refine ⟨K,hK,?_⟩
  have hf : allowed 1 D ≤ atTop := inf_le_left
  filter_upwards [(move one_pos).eventually he,(eventually_gt_atTop 1).filter_mono hf,
    (eventually_ge_atTop L₀).filter_mono hf] with L hu hl hm b c hb
  have hh := hu b c hb L hm
  rw [scale_identity 1 hl,one_mul] at hh
  exact hh.critical (by simp)

end Law

end
end Tidal.Letter
