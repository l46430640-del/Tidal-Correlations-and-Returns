import Tidal.Volterra.Parameters
import Tidal.Volterra.Invert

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


def residual (p : Trajectory P) (f : P × E → E) (X : Trajectory E) :=
  X - integral (transform p f X)

def Solves (p : Trajectory P) (U : Set (P × E)) (f : P × E → E) (z : E)
    (X : Trajectory E) :=
  Safe p U X ∧ residual p f X = ContinuousMap.const unitInterval z

theorem residual_smooth (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : Safe p U X) :
    ContDiffAt ℝ ∞ (residual p f) X :=
  contDiffAt_id.sub ((integral (E := E)).contDiff.contDiffAt.comp X (transform_smooth hu hf hx))

theorem residual_derivative (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : Safe p U X) :
    HasFDerivAt (residual p f) (1-integral*operator (linearize p f X)) X :=
  (hasFDerivAt_id _).sub ((integral (E := E)).hasFDerivAt.comp X (transform_deriv hu hf hx))

omit [NormedSpace ℝ P] in
theorem Solves.formula (h : Solves p U f z X) :
    X = ContinuousMap.const unitInterval z+integral (transform p f X) :=
  sub_eq_iff_eq_add.mp h.2

omit [NormedSpace ℝ P] in
theorem Solves.start (h : Solves p U f z X) : X 0 = z := by
  exact (congrArg (fun y : Trajectory E => y 0) h.formula).trans (by
    rw [ContinuousMap.add_apply,starts,add_zero]; rfl)

theorem Solves.smooth (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (h : Solves p U f z X) :
    ∃ S : E → Trajectory E, S z = X ∧ ContDiffAt ℝ ∞ S z ∧
      ∀ᶠ y in 𝓝 z, Solves p U f y (S y) := by
  obtain ⟨e,he⟩ := reverse (linearize p f X)
  obtain ⟨H,hH,hd,hs⟩ := invert (residual_smooth hu hf h.1)
    ⟨e,by rw [he]; exact residual_derivative hu hf h.1⟩
  rw [h.2] at hH hd hs
  let c : E →L[ℝ] Trajectory E := ContinuousLinearMap.const ℝ unitInterval
  change ContDiffAt ℝ ∞ H (c z) at hd
  have hc := hd.comp z c.contDiff.contDiffAt
  have ha := h.1.near hu
  rw [← hH] at ha
  refine ⟨H ∘ c,hH,hc,?_⟩
  filter_upwards [hc.continuousAt.eventually ha,(c.continuous.tendsto z).eventually hs]
    with y hy hg
  exact ⟨hy,hg⟩

end
end Tidal.Volterra
