import Tidal.Photon.Structure

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {μ q : Plane} {u : unitInterval} {X : Film} (h : Travel o l)

def sheet (h : Travel o l) (c : ℝ) (u : unitInterval) (a : ℝ) (μ q : Plane) :=
  (evolve h c u a ((μ,q),0)).1.2

def sector (a : ℝ) (μ : Plane) := {q : Plane | ((μ,q),(0:Plane)) ∈ alive a}

theorem sector_open (a : ℝ) (μ : Plane) : IsOpen (sector a μ) :=
  (open_alive a).preimage (show Continuous (fun q : Plane => ((μ,q),(0:Plane))) by fun_prop)

theorem sheet_value (c : ℝ) (u : unitInterval) (a : ℝ) (z : Space) :
    (evolve h c u a z).1.2 = sheet h c u a z.1.1 z.1.2 :=
  congrArg Prod.snd (triangular h c u a z).1

theorem plane_live (c : ℝ) (u : unitInterval) (a : ℝ) (μ q : Plane) :
    sheet h c u a μ q ∈ sector a μ ↔ q ∈ sector a μ := by
  have hh := live_iff h c u a ((μ,q),0)
  simp only [alive,mem_ofPred_eq,projection] at hh
  exact hh

theorem plane_fixed (c : ℝ) (u : unitInterval) (h0 : q ∉ sector a μ) :
    sheet h c u a μ q = q := by
  unfold sheet evolve
  rw [if_neg (show ((μ,q),0) ∉ alive a from h0)]

theorem sheet_measurable (c : ℝ) (u : unitInterval) (a : ℝ) (μ : Plane) :
    Measurable (sheet h c u a μ) :=
  ((measurable h c u a).comp
    (show Measurable (fun q : Plane => ((μ,q),(0:Plane))) by fun_prop)).fst.snd

theorem slice_track (hx : (a,X) ∈ tracks o c l) (hz : X 0 ∈ alive a) (u : unitInterval) :
    (X u).1.2 = sheet h c u a (X 0).1.1 (X 0).1.2 := by
  rw [← sheet_value,live h c u hz,send,← determined h c hx hz rfl]

theorem lift_sheet (c : ℝ) (u : unitInterval) (hq : q ∈ sector a μ) :
    ∃ X : Film, (a,X) ∈ tracks o c l ∧ X 0 = ((μ,q),0) ∧
      (X u).1.2 = sheet h c u a μ q :=
  ⟨_,propagates h c a ((μ,q),0),initial h c a _,congrArg (fun z : Space => z.1.2)
    (live h c u (show ((μ,q),0) ∈ alive a from hq)).symm⟩

end
end Tidal.Photon
