import Tidal.Generic.Recurrent

open Set Filter Topology Real
namespace Tidal.Generic
noncomputable section
open Turn Turn.State Flux Selection Pulse Letter BianchiIX MeasureTheory
open scoped Classical ENNReal

open Shadow
variable {x : State} {C t δ σ l : ℝ} {u : Base} {a : Train}
  {θ : ℝ → ℝ} {v : ℝ → Particle.Velocity}

structure Checkpoint (x : State) (C δ t : ℝ) (u : Base) (σ l : ℝ) (a : Train) : Prop
    extends Station x C t u σ l where
  launch : Launch a (datum u l)
  control : Controlled a C
  margin : 0 < δ
  travel : Data.reach (u 0) < δ
  stable : Cutoff.StableOn a δ
  accurate : ∀ i, Verified a i δ

theorem checkpoint (hr : Recurs x C) (hd : 0 < δ) (L : ℝ) :
    ∃ t u σ l a, L ≤ t ∧ L ≤ u 0 ∧ Checkpoint x C δ t u σ l a := by
  obtain ⟨A,hA⟩ := verified C hd
  obtain ⟨B,hB⟩ := Cutoff.stableOn C hd
  obtain ⟨D,hD⟩ := eventually_atTop.1 (Data.reach_small hd)
  obtain ⟨t,u,σ,l,ht,hu,h⟩ := hr (max L (max A (max B D)))
  obtain ⟨a,ha⟩ := Selection.launch h.member.1.1 rfl
  have e := controlled h.family h.member ha
  simp only [max_le_iff] at hu
  exact ⟨t,u,σ,l,a,(max_le_iff.mp ht).1,hu.1,h,ha,e,hd,hD _ hu.2.2.2,
    hB a e (hu.2.2.1.trans ha.T_eq.ge),hA a e (hu.2.1.trans ha.T_eq.ge)⟩

namespace Checkpoint

variable (h : Checkpoint x C δ t u σ l a)
include h

theorem protected_path (hc : travelling a.o θ) (hθ : 2*δ ≤ |sin (θ 0)|) :
    complete a θ δ := by
  have hp := Data.path h.control.tail (θ := θ) (by
    intro s hs
    obtain ⟨w,hw,hv⟩ := hc _ hs
    refine ⟨_,hv,?_⟩
    rw [abs_mul,abs_of_pos (a.o.rpos hs)]
    exact mul_le_of_le_one_right (a.o.rpos hs).le hw)
  refine fun i => ⟨h.accurate i,fun s hs => ⟨?_,hc _ (Pulse.active hs)⟩⟩
  have he := hp (le_refl _) (Pulse.active hs)
  rw [Data.launch_budget h.launch,h.launch.start] at he
  have hb : 0 < Data.budget a.o s := Data.reach_pos _
  have hg := (abs_abs_sub_abs_le_abs_sub _ _).trans
    ((abs_sin_sub_sin_le (θ s) (θ 0)).trans he)
  linarith only [h.travel,hθ,hb,(abs_le.mp hg).1]

theorem observe (hv : Particle.Geodesic a.o θ v) (hθ : 2*δ ≤ |sin (θ 0)|) :
    ∃ b : Logbook (u 0) C (Selection.record u l), b.a = a ∧ b.θ = θ ∧ b.v = v := by
  obtain ⟨j,hj⟩ := Timing.chain h.family h.member h.launch
  have he := h.protected_path (travels hv) hθ
  obtain ⟨w,hw⟩ := Pulse.record hj he
  exact ⟨⟨a,j,θ,v,w,δ,h.launch.T_eq,h.margin,hv,
    ⟨h.control,h.launch.zero.trans h.launch.start.symm,h.stable,he⟩,hj,hw⟩,rfl,rfl,rfl⟩

theorem any_direction {θ₀ : ℝ} (hθ : 2*δ ≤ |sin θ₀|)
    {v₀ : Particle.Velocity} (hv : v₀.unit) (c : ℝ) :
    ∃ b : Logbook (u 0) C (Selection.record u l), b.a = a ∧ b.θ 0 = θ₀ ∧ b.start = v₀ := by
  obtain ⟨hg,hx,hw⟩ := Particle.all_directions h.launch.start c θ₀ v₀ hv
  obtain ⟨b,hb,he,hv'⟩ := h.observe hg (hx.symm ▸ hθ)
  exact ⟨b,hb,by rwa [he],by rwa [Logbook.start,hv']⟩

end Checkpoint

end
end Tidal.Generic
