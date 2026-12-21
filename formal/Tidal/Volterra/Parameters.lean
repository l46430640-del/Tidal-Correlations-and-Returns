import Tidal.Volterra.Primitive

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
  {U : Set (P × E)} {f : P × E → F}


def injection : Trajectory E →L[ℝ] Trajectory (P × E) :=
  operator (ContinuousMap.const _ (ContinuousLinearMap.inr ℝ P E))

def graph (p : Trajectory P) (X : Trajectory E) : Trajectory (P × E) :=
  ⟨fun t => (p t,X t),p.continuous.prodMk X.continuous⟩

theorem graph_eq (p : Trajectory P) :
    graph (E := E) p = fun X => graph p (0 : Trajectory E)+injection X := by
  funext X
  ext t <;> simp [graph,injection,operator_apply]

theorem graph_deriv (p : Trajectory P) (X : Trajectory E) :
    HasFDerivAt (graph p) injection X := by
  rw [graph_eq]
  exact (injection (E := E) (P := P)).hasFDerivAt.const_add _

theorem graph_smooth (p : Trajectory P) : ContDiff ℝ ∞ (graph (E := E) p) := by
  rw [graph_eq]
  exact contDiff_const.add (injection (E := E) (P := P)).contDiff

def transform (p : Trajectory P) (f : P × E → F) (X : Trajectory E) :=
  lift f (graph p X)

def tangent (f : P × E → F) (a : P) (x : E) :=
  (fderiv ℝ f (a,x)).comp (ContinuousLinearMap.inr ℝ P E)

def linearize (p : Trajectory P) (f : P × E → F) (X : Trajectory E) :
    Trajectory (E →L[ℝ] F) :=
  ⟨fun t => (transform p (fderiv ℝ f) X t).comp (ContinuousLinearMap.inr ℝ P E),by fun_prop⟩

def Safe (p : Trajectory P) (U : Set (P × E)) (X : Trajectory E) :=
  graph p X ∈ paths unitInterval U

theorem Safe.near (h : Safe p U X) (hu : IsOpen U) :
    ∀ᶠ Y in 𝓝 X, Safe p U Y :=
  (graph_smooth (E := E) p).continuous.continuousAt ((open_paths hu).mem_nhds h)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ P] in
theorem transform_apply (hf : ContinuousOn f U) (hx : Safe p U X) (t : unitInterval) :
    transform p f X t = f (p t,X t) := lift_apply hf hx t

theorem linearize_apply (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : Safe p U X)
    (t : unitInterval) : linearize p f X t = tangent f (p t) (X t) := by
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen hu).mp hf).2
  exact congrArg (fun A : (P × E) →L[ℝ] F => A.comp (ContinuousLinearMap.inr ℝ P E))
    (transform_apply hd.continuousOn hx t)

theorem transform_deriv (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : Safe p U X) :
    HasFDerivAt (transform p f) (operator (linearize p f X)) X :=
  (differential hu hf hx).comp X (graph_deriv p X)

theorem transform_smooth (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : Safe p U X) :
    ContDiffAt ℝ ∞ (transform p f) X :=
  ((superpose hu hf).contDiffAt ((open_paths hu).mem_nhds hx)).comp X
    (graph_smooth (E := E) p).contDiffAt

end
end Tidal.Volterra
