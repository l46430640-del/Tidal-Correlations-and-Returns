import Tidal.Tangent.Square
import Tidal.Tangent.Null

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

theorem sharp (ht : ‖t‖ < 1) (hw : invariant W = 0) (hp : 0 < power W) (H : Mat) :
    (1-‖t‖^2)*‖Matrix.trace (W*H)‖^2 ≤ power W * energy t H := by
  let x := Matrix.trace (W*H)
  let a := x / (power W:ℂ)
  have hh : invariant (a • Wᴴ) = 0 := by rw [invariant_smul,adjoint,hw,star_zero,mul_zero]
  have hx : star a * x = (↑(‖x‖^2 / power W):ℂ) := by
    unfold a
    rw [star_div₀,div_mul_eq_mul_div,Complex.star_def,
      Complex.conj_ofReal,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      Complex.ofReal_div]
  have ha : 2*(Matrix.trace ((a • Wᴴ)ᴴ*H)).re-power (a • Wᴴ) = ‖x‖^2 / power W := by
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,Matrix.smul_mul,
      Matrix.trace_smul,smul_eq_mul,power_smul,power_adjoint,hx,Complex.ofReal_re]
    unfold a
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    field_simp
    ring
  have he := complete hh ht H
  rw [ha,← mul_div_assoc,div_le_iff₀ hp,mul_comm _ (power W)] at he
  exact he

theorem transfer (h : Ray M V t) (hw : TangentShape V W) (hd : weight (M-N) ≤ r*clearance M) :
    (1-‖t‖^2)*‖Matrix.trace (W*(N-V))‖^2 ≤
    power W*(‖t‖*‖invariant N‖-(1-r^2)*clearance M^2) :=
  (sharp h.slope hw.null hw.positive _).trans (mul_le_mul_of_nonneg_left
    (le_sub_iff_add_le.mpr (inside h hd)) hw.positive.le)

end
end Tidal.Tangent
