import Tidal.Evolve.Return
import Tidal.Collar.Base

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Meridian
noncomputable section
open scoped NNReal

open Real Weighted Tidal.Frame Turn
open scoped ContDiff ENat
variable {s θ κ x w t ν φ n P C J U E : ℝ} {o : Orbit} {k : ℕ}

def step (κ s : ℝ) := exp (-κ-|s|)
def h (s ν θ x : ℝ) := tilt s (θ+ν*x)
def z (s ν θ x : ℝ) := spin s (θ+ν*x)
def b (s ν θ x : ℝ) := exp (-|s|)/cone s (θ+ν*x)

theorem units (s : ℝ) : |exp (-|s|)*cosh s| ≤ 1 ∧ |exp (-|s|)*sinh s| ≤ 1 := by
  have hh : cosh s+|sinh s| = exp |s| := by rw [abs_sinh,← cosh_add_sinh,cosh_abs]
  have hc := cosh_pos s
  simp only [abs_mul,abs_of_pos (exp_pos _),abs_of_pos hc]
  simp only [exp_neg,inv_mul_le_iff₀
    (exp_pos _),mul_one]
  constructor <;> linarith [abs_nonneg (sinh s)]

theorem dh (s ν θ x : ℝ) :
    HasDerivAt (h s ν θ) (ν * z s ν θ x / cone s (θ+ν*x)) x := by
  simpa only [zero_mul,zero_add] using!
    dtilt (hasDerivAt_const x s) (Collar.angle_deriv θ ν x)

theorem dz (s ν θ x : ℝ) :
    HasDerivAt (z s ν θ) (-(ν * h s ν θ x / cone s (θ+ν*x))) x := by
  simpa only [neg_zero,zero_mul,zero_sub] using!
    dspin (hasDerivAt_const x s) (Collar.angle_deriv θ ν x)

theorem dh' (s κ θ : ℝ) :
    D (step κ s) (h s (exp κ) θ) = b s (exp κ) θ*z s (exp κ) θ := by
  have ht : step κ s *exp κ = exp (-|s|) := by rw [step,← exp_add]; congr 1; ring
  funext x
  rw [D,(dh ..).deriv,Pi.mul_apply,b,← ht]
  ring

theorem dz' (s κ θ : ℝ) :
    D (step κ s) (z s (exp κ) θ) = fun x => (-1)*(b s (exp κ) θ*h s (exp κ) θ) x := by
  have ht : step κ s *exp κ = exp (-|s|) := by rw [step,← exp_add]; congr 1; ring
  funext x
  rw [D,(dz ..).deriv,Pi.mul_apply,b,← ht]
  ring

theorem bend (s ν θ x : ℝ) :
    b s ν θ x = exp (-|s|)*cosh s - exp (-|s|)*sinh s*h s ν θ x := by
  rw [b,← mul_one_div,cone_inverse,h]
  ring

end
end Tidal.Meridian
