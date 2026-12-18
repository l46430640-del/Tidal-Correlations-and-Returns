import Tidal.Precision.Power

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical

open scoped Matrix.Norms.Frobenius

theorem frobenius (M : Mat) : weight M = ‖M‖ := by
  simp only [Matrix.frobenius_norm_def,weight,power,Complex.normSq_eq_norm_sq,
    Real.sqrt_eq_rpow,Real.rpow_two]

theorem square (M : Mat) : weight M ^ 2 = power M := Real.sq_sqrt (pos M)

theorem pairing (M N : Mat) : ‖Matrix.trace (M*N)‖ ≤ weight M * weight N := by
  have hp : 0 ≤ weight M * weight N := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let s := (Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3))
  apply (sq_le_sq₀ (norm_nonneg _) hp).mp
  rw [mul_pow,square,square]
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun ij => ‖M ij.1 ij.2‖)
    (fun ij => ‖N ij.2 ij.1‖)
  have hq := norm_sum_le s (fun ij => M ij.1 ij.2 * N ij.2 ij.1)
  simp only [norm_mul] at hq
  have hb := (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans h
  simp only [s,Finset.sum_product,← Complex.normSq_eq_norm_sq] at hb
  rw [Finset.sum_comm (f := fun i j => Complex.normSq (N j i))] at hb
  simpa only [power,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.normSq_eq_norm_sq] using hb

theorem product (M N : Mat) : weight (M*N) ≤ weight M * weight N := by
  simp only [frobenius]
  exact Matrix.frobenius_norm_mul M N

theorem cubic_bound (M : Mat) : ‖Matrix.trace (M^3)‖ ≤ weight M^3 := by
  rw [pow_succ M,pow_succ (weight M),sq, sq]
  exact (pairing _ _).trans (mul_le_mul_of_nonneg_right (product _ _) (Real.sqrt_nonneg _))

/-- Absolute perturbation bounds, with the actual power of the square
rather than the square of the power in the leading cubic term. -/
theorem quadratic_error (M E : Mat) :
    ‖invariant (M-E) - invariant M‖ ≤ 2 * weight M * weight E + power E := by
  rw [invariant_sub,show invariant M + invariant E - 2*Matrix.trace (M*E) - invariant M =
    invariant E - 2*Matrix.trace (M*E) by ring, add_comm]
  refine (norm_sub_le _ _).trans (add_le_add (shadow _) ?_)
  rw [norm_mul,Complex.norm_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left (pairing _ _) two_pos.le

theorem cubic_sub (M E : Mat) :
    Matrix.trace ((M-E)^3) - Matrix.trace (M^3) =
      3*Matrix.trace (M*E^2) - 3*Matrix.trace (M^2*E) - Matrix.trace (E^3) := by
  simp only [pow_succ,pow_zero,one_mul,sub_mul,mul_sub,Matrix.trace_sub]
  rw [Matrix.trace_mul_cycle E M E,Matrix.trace_mul_cycle M E E,
    Matrix.trace_mul_cycle E M M,Matrix.trace_mul_cycle M E M,
    mul_assoc E E M,mul_assoc M M E,Matrix.trace_mul_comm E (E*M),
    Matrix.trace_mul_comm M (M*E),Matrix.trace_mul_cycle E M E,
    Matrix.trace_mul_comm (E*E) M]
  ring

theorem cubic_residual (M E : Mat) :
    ‖Matrix.trace ((M-E)^3)-Matrix.trace (M^3)+3*Matrix.trace (M^2*E)‖ ≤
      3*weight M*weight E^2+weight E^3 := by
  rw [cubic_sub,sub_right_comm,sub_add_cancel]
  apply (norm_sub_le ..).trans
  rw [norm_mul,Complex.norm_ofNat,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ((pairing _ _).trans (mul_le_mul_of_nonneg_left
    (by rw [sq,sq]; exact product _ _) (Real.sqrt_nonneg _))) (by norm_num)) (cubic_bound _)

theorem cubic_error (M E : Mat) :
    ‖Matrix.trace ((M-E)^3) - Matrix.trace (M^3)‖ ≤
      3 * weight (M^2) * weight E + 3 * weight M * weight E^2 + weight E^3 := by
  have h := norm_le_norm_add_norm_sub
    (Matrix.trace ((M-E)^3)-Matrix.trace (M^3)+3*Matrix.trace (M^2*E))
    (Matrix.trace ((M-E)^3)-Matrix.trace (M^3))
  rw [add_sub_cancel_left,norm_mul,Complex.norm_ofNat] at h
  linarith only [h,cubic_residual M E,pairing (M^2) E]

end
end Tidal.Precision
