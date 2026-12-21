import Tidal.Volterra.Equation
import Tidal.Volterra.Curve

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


variable {S : E → Trajectory E} {t : ℝ}

structure Family (p : Trajectory P) (U : Set (P × E)) (f : P × E → E)
    (z : E) (S : E → Trajectory E) : Prop where
  smooth : ContDiffAt ℝ ∞ S z
  nearby : ∀ᶠ y in 𝓝 z, Solves p U f y (S y)

theorem family (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (h : Solves p U f z X) :
    ∃ S, S z = X ∧ Family p U f z S := by
  obtain ⟨S,hs,hd,hn⟩ := h.smooth hu hf
  exact ⟨S,hs,hd,hn⟩

omit [NormedSpace ℝ P] in
theorem Solves.along (h : Solves p U f z X) (hf : ContinuousOn f U)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (extend X) (f (extend p t,extend X t)) t := by
  have hd := (relation h.start).mp h.formula t ht
  exact (transform_apply hf h.1 (projIcc _ _ zero_le_one t)) ▸ hd

namespace Family
variable (s : Family p U f z S)
include s

omit [NormedSpace ℝ P] in
theorem solves : Solves p U f z (S z) := s.nearby.self_of_nhds

omit [NormedSpace ℝ P] in
theorem derivative : HasFDerivAt S (fderiv ℝ S z) z :=
  (s.smooth.differentiableAt (by simp)).hasFDerivAt

theorem variation (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (v : E) :
    let Y := fderiv ℝ S z v
    Y = ContinuousMap.const unitInterval v+integral (operator (linearize p f (S z)) Y) := by
  let c : E →L[ℝ] Trajectory E := ContinuousLinearMap.const ℝ unitInterval
  have hs := (residual_derivative hu hf s.solves.1).comp z s.derivative
  have he : (residual p f ∘ S) =ᶠ[𝓝 z] c := s.nearby.mono fun _ hy => hy.2
  have hd := hs.unique (c.hasFDerivAt.congr_of_eventuallyEq he)
  exact sub_eq_iff_eq_add.mp (congrArg (fun g : E →L[ℝ] Trajectory E => g v) hd)

theorem variational (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (v : E) :
    let Y := fderiv ℝ S z v
    Y 0 = v ∧ ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (extend Y)
      (tangent f (extend p t) (extend (S z) t) (extend Y t)) t := by
  have h := s.variation hu hf v
  let Y := fderiv ℝ S z v
  have hy : Y 0 = v :=
    (congrArg (fun y : Trajectory E => y 0) h).trans (by
      rw [ContinuousMap.add_apply,starts,add_zero]; rfl)
  refine ⟨hy,fun t ht => ?_⟩
  have he := (relation hy).mp h t ht
  have hh := linearize_apply hu hf s.solves.1 (projIcc _ _ zero_le_one t)
  exact he.congr_deriv (congrArg (fun A : E →L[ℝ] E => A (extend Y t)) hh)

end Family

end
end Tidal.Volterra
