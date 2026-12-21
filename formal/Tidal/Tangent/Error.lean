import Tidal.Tangent.Residual

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

def impact (M N : Mat) (s : ℝ) := s^2*‖special N-special M‖
def leading (V W N : Mat) (s : ℝ) :=
  s^2 * (6*‖principal W (N-V)‖^2/‖invariant N‖^3)
def budget (M V : Mat) (t : ℂ) := 24*loss V t/‖invariant M‖^2

theorem reduce (h : Ray M V t) (hf : Critical.third V = 0) (hs : 0 < s)
    (hr : 1-s ∈ Ico (0:ℝ) 1) (hd : weight (M-N) ≤ (1-s)*clearance M)
    (hn : weight (N-V) ≤ 1) :
    |s^2*‖special N‖-leading V (part V) N s| ≤
    budget M V t*(‖Critical.third N‖+‖principal (part V) (N-V)‖) := by
  let u := Critical.third N
  let v := principal (part V) (N-V)
  have he := h.lower hd
  have hx := h.visible
  have hy := norm_pos_iff.mpr (h.safe hr hd)
  have hh : s*‖invariant M‖ ≤ 2*‖invariant N‖ := by
    linarith only [he,mul_nonneg (mul_nonneg hs.le hr.1) hx.le]
  have ha := remainder h hf (hd.trans (mul_le_of_le_one_left (clearance_nonneg _) hr.2.le)) hn
  have hb : |‖u‖^2-‖v‖^2| ≤ loss V t * ‖invariant N‖ * (‖u‖+‖v‖) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_norm_sub_norm_le u v).trans ha) (by positivity)
  have ht : 0 ≤ loss V t := by
    have hp : 0 ≤ weight V := sqrt_nonneg _
    exact div_nonneg (by positivity) (sub_nonneg.mpr h.slope.le)
  rw [Critical.special_norm,leading,← mul_sub,← sub_div,← mul_sub,abs_mul,abs_div,abs_mul,
    abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 6),
    abs_of_pos (pow_pos hy _),budget]
  change s^2*(6*|‖u‖^2-‖v‖^2|/‖invariant N‖^3) ≤ _*(‖u‖+‖v‖)
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 6)) (pow_pos hy 3).le) (sq_nonneg s))
  have hh' := pow_le_pow_left₀ (mul_nonneg hs.le hx.le) hh 2
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh'
    (show 0 ≤ loss V t*(‖u‖+‖v‖) by positivity)]

end
end Tidal.Tangent
