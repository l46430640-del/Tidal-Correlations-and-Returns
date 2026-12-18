import Tidal.Guard.Division

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open scoped Classical

variable {x y : ℂ} {c r h : ℝ}

/-- Relative amplification at fractional distance r towards a cubic pole. -/
def gain (r : ℝ) := 1/(1-r)^3 - 1

theorem gain_pos (hr : 0 < r) (hr' : r < 1) : 0 < gain r :=
  sub_pos.mpr ((one_lt_div (by have := sub_pos.mpr hr'; positivity)).mpr
    (pow_lt_one₀ (sub_nonneg.mpr hr'.le) (sub_lt_self _ hr) (by decide)))

private theorem square_shift (hr : 0 ≤ r) (hr' : r < 1) (hh : 0 ≤ h)
    (hx : ‖x-1‖ ≤ r*h) : ‖x^2-1‖ ≤ (2+h)*r*h := by
  have ht : ‖x+1‖ ≤ 2+h := by
    rw [show x+1 = x-1+2 by ring]
    refine (norm_add_le ..).trans ?_
    rw [Complex.norm_ofNat]
    linarith only [hx,mul_le_of_le_one_left hh hr'.le]
  rw [show x^2-1 = (x-1)*(x+1) by ring,norm_mul]
  exact (mul_le_mul hx ht (norm_nonneg _) (by positivity)).trans_eq (by ring)

-- Multiplying by c^3 first keeps the estimate finite right up to the pole.
private theorem divide (hc : 0 < c) (hy : c ≤ ‖y‖) :
    ‖x^2/y^3-1‖*c^3 ≤ ‖x^2-1‖ + ‖y-1‖*(1+c+c^2) := by
  have hn := hc.trans_le hy
  have hz : ‖y^2+y+1‖ ≤ 1+‖y‖+‖y‖^2 := by
    refine (norm_add_le ..).trans ?_
    rw [norm_one]
    linarith only [norm_add_le (y^2) y,norm_pow y 2]
  have ht : ‖x^2-y^3‖ ≤ ‖x^2-1‖ + ‖y-1‖*(1+‖y‖+‖y‖^2) := by
    rw [show x^2-y^3 = x^2-1-(y-1)*(y^2+y+1) by ring]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul]
    gcongr
  rw [div_sub_one (pow_ne_zero _ (norm_pos_iff.mp hn)),norm_div,norm_pow,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
  have he : (1+‖y‖+‖y‖^2)*c^3 ≤ (1+c+c^2)*‖y‖^3 := by
    linarith only [pow_le_pow_left₀ hc.le hy 3,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hy 2) (show 0 ≤ c*‖y‖ by positivity),
      mul_le_mul_of_nonneg_right hy (show 0 ≤ c^2*‖y‖^2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (norm_nonneg (y-1)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hy 3) (norm_nonneg (x^2-1))]

theorem pole_bound (hr : 0 ≤ r) (hr' : r < 1) (hh : 0 ≤ h)
    (hx : ‖x-1‖ ≤ r*h) (hy : ‖y-1‖ ≤ r*(1+h)) (hl : (1-r)*max (1/16) (1-h) ≤ ‖y‖) :
    ‖x^2/y^3-1‖ ≤ (1+(3+h)*h)/(max (1/16) (1-h))^3*gain r := by
  let d := 1-r
  have hd : 0 < d := sub_pos.mpr hr'
  let w := max (1/16) (1-h)
  have he : 0 < w := lt_max_of_lt_left (by norm_num)
  have hc := mul_pos hd he
  have hc' := mul_le_of_le_one_right hd.le
    (show w ≤ 1 from max_le (by norm_num) (by linarith))
  have ha : r ≤ 1-d^3 := by
    have hd' : d ≤ 1 := sub_le_self _ hr
    linarith only [pow_le_of_le_one hd.le hd' (by decide : 3 ≠ 0),show d = 1-r from rfl]
  apply le_of_mul_le_mul_right _ (pow_pos hc 3)
  calc
    _ ≤ ‖x^2-1‖ + ‖y-1‖*(1+d*w+(d*w)^2) := divide hc hl
    _ ≤ (2+h)*r*h + r*(1+h)*(1+d+d^2) := by
      apply add_le_add (square_shift hr hr' hh hx)
      gcongr
    _ = (2+h)*r*h + (1+h)*(1-d^3) := by unfold d; ring
    _ ≤ (1+(3+h)*h)*(1-d^3) := by
      linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ (2+h)*h by positivity)]
    _ = _ := by
      change _ = (1+(3+h)*h)/w^3*(1/d^3-1)*(d*w)^3
      field_simp

theorem pole_upper (hr : 0 ≤ r) (hr' : r < 1) (hh : 0 ≤ h) (hh' : h ≤ 1/10)
    (hx : ‖x-1‖ ≤ r*h) (hy : ‖y-1‖ ≤ r*(1+h)) (hl : (1-r)*max (1/16) (1-h) ≤ ‖y‖) :
    ‖x^2/y^3-1‖ ≤ (1+10*h)*gain r := by
  have he : (1/16:ℝ) ≤ 1-h := by linarith
  have hg : 0 ≤ gain r := by
    rcases hr.eq_or_lt with rfl|h
    · norm_num [gain]
    exact (gain_pos h hr').le
  refine (pole_bound hr hr' hh hx hy hl).trans (mul_le_mul_of_nonneg_right ?_ hg)
  rw [max_eq_right he,div_le_iff₀ (pow_pos (by linarith) 3)]
  have h₁ : 1-3*h ≤ (1-h)^3 := by
    linarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg h),sq_nonneg h]
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+10*h by positivity),
    mul_le_mul_of_nonneg_right hh' hh,hh]

theorem pole_lower (hr : 0 ≤ r) (hr' : r < 1) (hh : 0 ≤ h)
    (hh' : h ≤ 1/10) (hx : ‖x-1‖ ≤ r*h) :
    (1-3*h)*gain r ≤ ‖x^2/(↑(1-r:ℝ):ℂ)^3-1‖ := by
  have hd := sub_pos.mpr hr'
  have he : r ≤ 1-(1-r)^3 := by
    linarith only [pow_le_of_le_one hd.le (sub_le_self _ hr) (by decide : 3 ≠ 0)]
  have ha := norm_sub_le (x^2-(↑(1-r:ℝ):ℂ)^3) (x^2-1)
  rw [sub_sub_sub_cancel_left,← Complex.ofReal_pow,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr.trans he)] at ha
  rw [Complex.ofReal_one,Complex.ofReal_pow] at ha
  rw [div_sub_one (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hd.ne')),norm_div,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,le_div_iff₀ (by positivity),gain,
    mul_assoc,sub_mul (1/_),div_mul_cancel₀ _ (by positivity),one_mul]
  linarith only [ha,square_shift hr hr' hh hx,mul_le_mul_of_nonneg_right he hh,
    mul_le_mul_of_nonneg_right hh' (show 0 ≤ r*h by positivity),mul_nonneg hr hh]

end
end Tidal.Guard
