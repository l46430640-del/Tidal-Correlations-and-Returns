import Tidal.Invariant.Free

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Invariant
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped ContDiff Classical
variable {o : Orbit} {n m p J W H E φ A B C F x y t θ : ℝ} {z : ℂ}

/-- Keep both the area and the twist terms inside the denominator
of the real quadratic test. This loses no power of the proper time. -/
theorem mixed (ht : o.a ≤ t) (θ : ℝ) :
    (o.φ t+3*o.R t^2)*o.e t^2*o.φ t ≤
      (1+o.amp t)*(8*lapse o t θ^4*‖scalar o (t,θ)‖)^2 := by
  have he := Surge.positive ht
  have hf := o.φpos ht
  have ha := o.amp_pos ht
  let b := o.φ t+3*o.R t^2
  have hb : 0 < b := by unfold b; positivity
  have hd : 3*o.e t+b ≤ (1+o.amp t)*b := by
    have hh : o.amp t*o.R t^2 = o.e t := div_mul_cancel₀ _ (sq_pos_of_pos (o.rpos ht)).ne'
    unfold b
    linarith only [hh,mul_pos hf ha]
  have hw := pow_le_pow_left₀ (by positivity) (free ht hb le_rfl θ) 2
  rw [mul_pow (b*_),sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity)] at hw
  apply le_of_mul_le_mul_left _ hb
  linarith only [hw,mul_le_mul_of_nonneg_right hd (sq_nonneg (8*lapse o t θ^4*‖scalar o (t,θ)‖))]

theorem cube (ht : o.a ≤ t) (θ : ℝ) :
    6*o.R t^2*o.e t^3*o.φ t^2 ≤
      (1+o.amp t)*√(1+o.amp t)*(8*lapse o t θ^4*‖scalar o (t,θ)‖)^3 := by
  have he := Surge.positive ht
  have hf := o.φpos ht
  have ha := o.amp_pos ht
  have hl := lapse_pos ht θ
  have hc : 36*o.φ t*o.R t^4 ≤ (o.φ t+3*o.R t^2)^3 := by
    linarith only [mul_le_mul_of_nonneg_right (show 3*o.R t^2 ≤ o.φ t+3*o.R t^2 by linarith)
      (sq_nonneg (o.φ t+3*o.R t^2)),
      mul_nonneg (sq_nonneg (o.φ t-3*o.R t^2)) (sq_nonneg (o.R t))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (_ * √_),mul_pow _ (√_),sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ o.e t^6*o.φ t^3 by positivity),
    pow_le_pow_left₀ (by positivity) (mixed ht θ) 3]

theorem geometry (ht : o.a ≤ t) (θ : ℝ) :
    lapse o t θ^4 ≤ 4*o.R t^8*o.φ t^2*(1+o.amp t) := by
  have hf := o.φpos ht
  have hr := o.rpos ht
  have h : cone (o.s t) θ^2 ≤ 4*(1+o.amp t) := by
    refine (pow_le_pow_left₀ (cone_pos ..).le (cone_upper (o.s t) θ) 2).trans ?_
    rw [mul_pow,cosh_sq,Orbit.amp]
    field_simp
    unfold Orbit.e Orbit.j
    linarith only [sq_nonneg (o.p t)]
  rw [lapse,show (4:ℕ) = 2*2 from rfl,pow_mul,mul_pow,mul_pow,mul_pow,sq_sqrt hf.le,root_sq]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ o.R t^8*o.φ t^2 by positivity)]

end
end Tidal.Invariant
