import Tidal.Return.Amplitude
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mild
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u x L s κ : ℝ}

/-- The turning amplitude on a logarithmic scale. -/
def span (o : Orbit) (t : ℝ) := log (4*o.amp t)/2

theorem wave_pos (ht : o.a ≤ t) : 0 < o.e t := by
  have := o.rpos ht
  exact (div_pos_iff_of_pos_right (by positivity : 0 < o.R t^2)).mp (o.amp_pos ht)

theorem span_rate (ht : o.a ≤ t) :
    HasDerivAt (span o) (o.n t*o.p t^2/o.e t) t := by
  have := o.amp_pos ht
  apply ((((o.damp ht).const_mul 4).log (by positivity)).div_const 2).congr_deriv
  have := o.rpos ht
  unfold Orbit.amp
  field_simp

theorem divergent (o : Orbit) : Tendsto (span o) atTop atTop :=
  (tendsto_log_atTop.comp (o.amplitude.const_mul_atTop (by norm_num : (0:ℝ) < 4))).atTop_div_const
    (by norm_num : (0:ℝ) < 2)

theorem span_eq (ht : o.a ≤ t) : exp (2*span o t) = 4*o.amp t := by
  have := o.amp_pos ht
  rw [span,mul_div_cancel₀ _ two_ne_zero,exp_log (by positivity)]

theorem wall_height (ht : o.a ≤ t) : 2*|sinh (o.s t)| ≤ exp (span o t) := by
  rw [← sq_le_sq₀ (by positivity) (by positivity),← exp_nat_mul]
  push_cast
  rw [span_eq ht,o.amp_eq ht]
  nlinarith only [sq_nonneg (o.p t/o.R t),sq_abs (sinh (o.s t))]

theorem width (ht : o.a ≤ t) (hl : 0 ≤ span o t) : |o.s t| ≤ span o t+1 := by
  rw [← exp_le_exp,exp_add]
  have h := wall_height ht
  rw [abs_sinh,sinh_eq] at h
  linarith only [h,exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (o.s t))),
    one_le_exp_iff.mpr hl,
    mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (span o t)).le]

private theorem double (x : ℝ) : exp (2*x) = exp x^2 := by rw [two_mul,exp_add,sq]

theorem wall (ht : o.a ≤ t) (hl : 0 < span o t) :
    o.j t^2/2-o.e t/span o t^2/2 ≤ (|o.s t|-span o t + log (span o t))*o.j t^2 := by
  have hj : 2*|sinh (o.s t)| ≤ exp |o.s t| := by
    rw [abs_sinh,sinh_eq]
    linarith only [exp_pos (-|o.s t|)]
  have hm : exp (-2*|o.s t|)*o.j t^2 ≤ o.R t^2/4 := by
    rw [neg_mul,exp_neg,double,inv_mul_le_iff₀ (by positivity),Orbit.j,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hj 2) (sq_nonneg (o.R t)),
      congrArg (fun a => a*o.R t^2) (sq_abs (sinh (o.s t)))]
  let z := |o.s t|-span o t + log (span o t)
  have hw : exp (-2*z)*o.j t^2 ≤ o.e t/span o t^2 := by
    rw [show -2*z = 2*span o t-2*log (span o t)+ -2*|o.s t| by unfold z; ring,
      exp_add,mul_assoc,exp_sub,span_eq ht,double,exp_log hl]
    refine (mul_le_mul_of_nonneg_left hm (by have := o.amp_pos ht; positivity)).trans ?_
    have := o.rpos ht
    rw [Orbit.amp]
    apply le_of_eq
    field_simp
  change _ ≤ z*_
  linarith only [hw,mul_le_mul_of_nonneg_right (add_one_le_exp (-2*z)) (sq_nonneg (o.j t))]

end
end Tidal.Mild
