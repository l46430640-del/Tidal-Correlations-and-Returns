import Tidal.Isolation.Powers
import Mathlib.Analysis.Calculus.ImplicitContDiff

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Isolation
noncomputable section
open scoped NNReal

open scoped Classical ContDiff
open Volterra
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [CompleteSpace E] {x : E} {g : E → E}

/-- At zero duration the derivative in the path variable is the identity. -/
theorem implicit (h : ContDiffAt ℝ ω g x) :
    ∃ u : ℝ → E, ContDiffAt ℝ ω u 0 ∧
      ∀ᶠ p : ℝ × E in 𝓝 (0,x), p.2 - p.1 • g p.2 = x → u p.1 = p.2 := by
  let H := fun p : ℝ × E => p.2 - p.1 • g p.2
  have hh : ContDiffAt ℝ ω H (0,x) :=
    contDiffAt_snd.sub (contDiffAt_fst.smul (h.comp (f := Prod.snd) (0,x) contDiffAt_snd))
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let j := ContinuousLinearMap.inr ℝ ℝ E
  have hi : ((fderiv ℝ H (0,x)).comp j).IsInvertible := by
    have he := (hh.differentiableAt hn).hasFDerivAt.comp (f := j) x j.hasFDerivAt
    rw [show H ∘ j = id from funext fun y => by simp [H,j]] at he
    rw [he.unique (hasFDerivAt_id x)]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
  refine ⟨_,hh.contDiffAt_implicitFunction hn hi,?_⟩
  filter_upwards [hh.eventually_apply_eq_iff_implicitFunction hn hi] with p hp hq
  exact hp.mp (hq.trans (by simp [H]))

end
end Tidal.Isolation
