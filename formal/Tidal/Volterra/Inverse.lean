import Tidal.Volterra.Boundary
import Mathlib.Analysis.Normed.Operator.Banach

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {M N : E → E} {a b : E → ℝ} {z : E} {Λ : E →L[ℝ] E →L[ℝ] ℝ}

theorem Exact.congr (h : Exact Λ M a z) (hm : N =ᶠ[𝓝 z] M) (ha : b =ᶠ[𝓝 z] a) :
    Exact Λ N b z := by
  refine ⟨h.smooth.congr_of_eventuallyEq hm,h.clock.congr_of_eventuallyEq ha,?_,?_⟩
  · intro v
    rw [ha.fderiv_eq,hm.fderiv_eq,hm.self_of_nhds,h.primitive]
  intro v w
  rw [hm.fderiv_eq,h.symplectic]

def Full (Λ : E →L[ℝ] E →L[ℝ] ℝ) :=
  ∀ v, (∀ w, (Λ.flip-Λ) v w = 0) → v = 0

theorem Exact.bijective [FiniteDimensional ℝ E] (h : Exact Λ M a z) (hp : Full Λ) :
    Function.Bijective (fderiv ℝ M z) := by
  have hi : Function.Injective (fderiv ℝ M z) := by
    intro v w he
    apply sub_eq_zero.mp
    apply hp
    intro u
    rw [← h.symplectic,map_sub,he,sub_self,map_zero]
    rfl
  exact ⟨hi,(LinearMap.injective_iff_surjective (f := (fderiv ℝ M z).toLinearMap)).mp hi⟩

variable [CompleteSpace E] [FiniteDimensional ℝ E]

theorem Exact.regular (h : Exact Λ M a z) (hp : Full Λ) :
    ∃ e : E ≃L[ℝ] E, HasFDerivAt M (e : E →L[ℝ] E) z := by
  obtain ⟨u,hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.mpr (h.bijective hp)
  refine ⟨ContinuousLinearEquiv.ofUnit u,?_⟩
  change HasFDerivAt M (↑u : E →L[ℝ] E) z
  rw [hu]
  exact (h.smooth.differentiableAt (by simp)).hasFDerivAt

theorem Exact.inverse {e : E ≃ₜ E} (h : Exact Λ e a z) (hp : Full Λ) :
    ContDiffAt ℝ ∞ e.symm (e z) := by
  obtain ⟨r,_,hr,he⟩ := invert h.smooth (h.regular hp)
  exact hr.congr_of_eventuallyEq (he.mono fun y hy => e.injective ((e.apply_symm_apply y).trans hy.symm))

end
end Tidal.Volterra
