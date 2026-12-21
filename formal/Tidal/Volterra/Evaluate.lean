import Tidal.Volterra.Family

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : Trajectory P} {X : Trajectory E}
  {U : Set (P × E)} {f : P × E → E}

variable [CompleteSpace E] {z : E}


variable {S : E → Trajectory E} {g : P × E → ℝ}

def atDate (S : E → Trajectory F) (t : unitInterval) (y : E) := S y t
def accumulated (p : Trajectory P) (g : P × E → ℝ) (S : E → Trajectory E)
    (y : E) := integral (transform p g (S y))

omit [CompleteSpace E] in
theorem evaluation {S : E → Trajectory F} (h : ContDiffAt ℝ ∞ S z) (t : unitInterval) :
    ContDiffAt ℝ ∞ (atDate S t) z ∧
      ∀ v, fderiv ℝ (atDate S t) z v = fderiv ℝ S z v t := by
  let d : Trajectory F →L[ℝ] F := ContinuousMap.evalCLM ℝ t
  have hd := d.hasFDerivAt.comp z (h.differentiableAt (by simp)).hasFDerivAt
  refine ⟨d.contDiff.contDiffAt.comp z h,?_⟩
  intro v
  exact congrArg (fun A : E →L[ℝ] F => A v) hd.fderiv

theorem Family.accumulate (s : Family p U f z S) (hu : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffAt ℝ ∞ (accumulated p g S) z ∧
      ∀ v, fderiv ℝ (accumulated p g S) z v =
        integral (operator (linearize p g (S z)) (fderiv ℝ S z v)) := by
  have hh := (transform_smooth hu hg s.solves.1).comp z s.smooth
  have hd := (transform_deriv hu hg s.solves.1).comp z s.derivative
  refine ⟨(integral (E := ℝ)).contDiff.contDiffAt.comp z hh,?_⟩
  intro v
  exact congrArg (fun A : E →L[ℝ] Trajectory ℝ => A v)
    ((integral (E := ℝ)).hasFDerivAt.comp z hd).fderiv

theorem Family.density (s : Family p U f z S) (hu : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (v : E) (t : unitInterval) :
    let Y := fderiv ℝ S z v
    fderiv ℝ (atDate (accumulated p g S) t) z v =
      integral (operator (linearize p g (S z)) Y) t := by
  obtain ⟨hd,he⟩ := s.accumulate hu hg
  rw [(evaluation hd t).2,he]

end
end Tidal.Volterra
