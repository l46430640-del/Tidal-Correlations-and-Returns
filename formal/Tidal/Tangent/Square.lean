import Tidal.Tangent.Gap

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

theorem difference (t : ℂ) (H Y : Mat) :
    energy t (H-Y) = energy t H+energy t Y-
      2*(Matrix.trace ((Yᴴ+star t • Y)*H)).re := by
  have he : (Matrix.trace (Hᴴ*Y)).re = (Matrix.trace (Yᴴ*H)).re := by
    rw [← Complex.conj_re (Matrix.trace (Hᴴ*Y)),← Complex.star_def,
      ← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rw [energy,power_sub,invariant_sub,energy,energy,add_mul,Matrix.trace_add,Matrix.smul_mul,
    Matrix.trace_smul,smul_eq_mul,he,Matrix.trace_mul_comm H Y,mul_sub,mul_add,
    mul_left_comm (star t) 2,two_mul (star t*_)]
  simp only [Complex.sub_re,Complex.add_re]
  ring

theorem normal_power (hy : invariant Y = 0) (ht : ‖t‖ < 1) :
    power (normal Y (-t)) = (1+‖t‖^2)*power Y := by
  have he : normal Y (-t)-Y = (-t) • Yᴴ := by
    rw [normal,neg_smul,sub_neg_eq_add,add_sub_cancel_left]
  simpa only [norm_neg] using (Projection.data hy he (by simpa only [norm_neg] using ht)).1

theorem span_energy (hy : invariant Y = 0) (ht : ‖t‖ < 1) :
    energy t (normal Y (-t)) = (1-‖t‖^2)*power Y := by
  rw [energy,quadratic hy,normal_power hy ht,
    show star t * (2*(-t)*↑(power Y)) =
      Complex.ofReal (-2*‖t‖^2*power Y) by
        rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat,
          Complex.star_def,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]; ring,
    Complex.ofReal_re]
  ring

theorem transform (Y : Mat) (t : ℂ) :
    (normal Y (-t))ᴴ+star t • normal Y (-t) = Complex.ofReal (1-‖t‖^2) • Yᴴ := by
  rw [normal,neg_neg,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose,smul_sub,smul_smul,
    mul_comm (star t),Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  abel

/-- Complete the square against a null direction. -/
theorem complete (hy : invariant Y = 0) (ht : ‖t‖ < 1) (H : Mat) :
    (1-‖t‖^2)*(2*(Matrix.trace (Yᴴ*H)).re-power Y) ≤ energy t H := by
  have hh := positive ht (H-normal Y (-t))
  rw [difference,span_energy hy ht,transform,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
    Complex.re_ofReal_mul] at hh
  linarith only [hh]

end
end Tidal.Tangent
