import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Common variables on one excursion. P is the signed momentum, A and C are
the two wall amplitudes A+ and A-, F is the positive square root of phi,
and g = H - P/2. All derivatives refer to lambda with dT = n dlambda.
-/

namespace Tidal.Turn
noncomputable section

structure FlightAt (P A C n F g : ℝ → ℝ) (t : ℝ) : Prop where
  wall : 0 ≤ C t ∧ C t ≤ A t
  hp : HasDerivAt P (C t ^ 2 - A t ^ 2) t
  ha : HasDerivAt A ((P t - n t) * A t) t
  hn : HasDerivAt n (-(F t)^2 / 2) t
  hf : HasDerivAt F ((2 * n t - g t - P t / 2) * F t) t
  hg : HasDerivAt g (A t * C t - C t ^ 2) t

/-- The exact radial constraint at either zero. -/
structure Zero (P n F g : ℝ) : Prop where
  hn : 0 < n
  hF : 0 < F
  energy : 4*n*(g+P/2-n) = P^2 + F^2

end
end Tidal.Turn
