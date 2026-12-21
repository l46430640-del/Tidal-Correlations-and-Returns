import Tidal.Circuit.Positive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Invariant
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped ContDiff Classical
variable {o : Orbit} {n m p J W H E φ A B C F x y t θ : ℝ} {z : ℂ}

def Q (A B C : ℝ) (z : ℂ) : ℂ := A + B*z + C*z^2

theorem coordinates (hz : ‖z‖ = 1) (A B C : ℝ) :
    ‖Q A B C z‖^2 = ((A+C)*z.re+B)^2 + ((A-C)*z.im)^2 := by
  have h : star z * z = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  rw [← mul_one ‖Q A B C z‖,← show ‖star z‖ = 1 by rw [norm_star,hz],← norm_mul,
    Q,add_mul,add_mul,show (B:ℂ)*z*star z = B by
      rw [mul_assoc,mul_comm z,h,mul_one],
    show (C:ℂ)*z^2*star z = C*z by rw [sq,← mul_assoc,mul_assoc,mul_comm z,h,mul_one],
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.star_def]
  simp only [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

/-- A value on the unit circle gives a real test parameter. No choice
of the sign of the imaginary part is needed. -/
theorem real_test (hz : ‖z‖ = 1) (ha : C < A) (B : ℝ) :
    let u := (2*A*z.re+B)/(A-C)
    A*‖Q A B C z‖^2 = (A-C)^2*(A+B*u+C*u^2) := by
  have h : z.re^2+z.im^2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  dsimp only
  rw [coordinates hz]
  have hh := sub_pos.mpr ha
  field_simp
  linear_combination A*(A-C)^2*h

theorem comparison {G : ℝ} (hz : ‖z‖ = 1) (hC : 0 < C) (hF : 0 < F) (h₁ : F ≤ A-C)
    (hg : 0 < G) (h₂ : ∀ u : ℝ, G ≤ A+B*u+C*u^2) :
    F^2*G ≤ (C+F)*‖Q A B C z‖^2 := by
  have hd := hF.trans_le h₁
  have ha := hC.trans (sub_pos.mp hd)
  have ht := real_test hz (sub_pos.mp hd) B
  have hu : (A-C)^2*G ≤ A*‖Q A B C z‖^2 := by
    rw [ht]
    exact mul_le_mul_of_nonneg_left (h₂ _) (sq_nonneg _)
  have hv : A*F^2 ≤ (C+F)*(A-C)^2 := by
    linarith only [show 0 ≤ (A-C-F)*(C*(A-C+F)+F*(A-C)) from
      mul_nonneg (by linarith only [h₁]) (by positivity)]
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_right hv hg.le,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ C+F by positivity)]

theorem bound (hz : ‖z‖ = 1) (hC : 0 < C) (hF : 0 < F) (h₁ : F ≤ A-C)
    (h₂ : ∀ u : ℝ, F ≤ A+B*u+C*u^2) :
    F^3 ≤ (C+F)*‖Q A B C z‖^2 := by
  rw [pow_succ]
  exact comparison hz hC hF h₁ hF h₂

end
end Tidal.Invariant
