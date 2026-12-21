import Tidal.Arrivals.Retained

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Arrivals
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}

structure Includes (s : Model) (a b : ℝ) : Prop where
  width : s.P ≤ b
  range : a ≤ b
  shifts : ∀ μ, ‖μ‖ ≤ a → ∀ p ∈ Voyage.range s.P a,
    Prescription.launch s.b μ p ∈ Voyage.range s.P b

theorem cover (s : Model) (a : ℝ) : ∃ b, Includes s a b := by
  let F (p : Plane × ℝ) := Marked.pairing p.1 (fun i => s.b i p.2)
  have hc : Continuous F := by
    have hμ (i : Fin 2) : Continuous (fun p : Plane × ℝ => p.1 i) :=
      (continuous_apply _).comp continuous_fst
    exact ((hμ 0).mul ((s.initial.smooth 0).continuous.comp continuous_snd)).add
      ((hμ 1).mul ((s.initial.smooth 1).continuous.comp continuous_snd))
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0 : Plane) a).prod
    (isCompact_Icc (a := 0) (b := s.P))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max s.P (max a (a+M)),le_max_left ..,le_max_of_le_right (le_max_left ..),?_⟩
  intro μ hμ q hq
  have hh := hM (μ,q 0)
    ⟨mem_closedBall_zero_iff.mpr hμ,Ico_subset_Icc_self (Voyage.in_cell hq.1)⟩
  exact ⟨hq.1,le_max_of_le_right (le_max_of_le_right
    ((abs_sub _ _).trans (add_le_add hq.2 hh)))⟩

theorem pull {U V : Plane → Prop} {e : ℝ≥0∞} (hb : Includes s a b) (hμ : ‖μ‖ ≤ a)
    (h : volume {p ∈ Voyage.range s.P b | ¬U p} ≤ e)
    (hh : ∀ᵐ p ∂volume, U (Prescription.launch s.b μ p) → V p) :
    volume {p ∈ Voyage.range s.P a | ¬V p} ≤ e := by
  apply le_trans _ (((Pilot.translation (Marked.measurable s.initial μ)).measure_preimage_le
    {p ∈ Voyage.range s.P b | ¬U p}).trans h)
  apply measure_mono_ae
  filter_upwards [hh] with p hp hc
  exact ⟨hb.shifts μ hμ p hc.1,fun he => hc.2 (hp he)⟩

end
end Tidal.Arrivals
