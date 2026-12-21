import Tidal.Surge.Excess
import Tidal.Invariant.Circle
import Tidal.Circuit.Cycle
import Tidal.Poles.Blowup

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Invariant
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped ContDiff Classical
variable {o : Orbit} {n m p J W H E φ A B C F x y t θ : ℝ} {z : ℂ}

def weight (o : Orbit) (t : ℝ) := √(o.φ t*(3*o.e t+o.φ t))

theorem weight_pos (ht : o.a ≤ t) : 0 < weight o t := by
  have := o.φpos ht
  have := Surge.positive ht
  unfold weight
  positivity

theorem weight_le (ht : o.a ≤ t) : weight o t ≤ 3/2 * o.h t^2 := by
  have he := Surge.positive ht
  have hf := o.φpos ht
  calc
    _ ≤ (3*o.e t+2*o.φ t)/2 := by
      rw [weight,sqrt_le_iff]
      exact ⟨by positivity,by linarith only [sq_nonneg (o.e t)]⟩
    _ ≤ _ := by linarith only [o.constraint ht,hf,sq_nonneg (2*o.n t-o.h t)]

theorem polynomial (ht : o.a ≤ t) (hz : ‖z‖ = 1) :
    o.φ t^2*o.e t ≤ weight o t*‖Circuit.test o t z‖ := by
  have he := Surge.positive ht
  have hf := o.φpos ht
  have h := bound hz (show 0 < a₂ o t by unfold a₂; positivity)
    (mul_pos hf he) ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he.le).trans
      (Surge.separation ht).le) (Circuit.positive ht)
  change (o.φ t*o.e t)^3 ≤ (3*o.e t^2+o.φ t*o.e t)*‖Circuit.test o t z‖^2 at h
  apply le_of_sq_le_sq _ (mul_nonneg (weight_pos ht).le (norm_nonneg _))
  rw [mul_pow,mul_pow,weight,sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ he
  linarith only [mul_le_mul_of_nonneg_left h hf.le]

theorem magnitude (ht : o.a ≤ t) (θ : ℝ) :
    8*lapse o t θ^4*‖scalar o (t,θ)‖ = ‖Circuit.test o t (Circuit.wave o t θ)‖ := by
  have hl := lapse_pos ht θ
  have hz : ‖Circuit.wave o t θ‖ = 1 := Tides.phase_norm (pose_valid ht _)
  have hc : 0 < coeff o (t,θ) := coeff_pos (x := (t,θ)) ht
  rw [Circuit.magnitude ht,norm_mul,norm_mul,norm_pow,hz,one_pow,one_mul,
    Complex.norm_real,Real.norm_of_nonneg hc.le,coeff_eq (x := (t,θ)) ht]
  simp only
  field_simp

end
end Tidal.Invariant
