import Tidal.Gauge.Power

open Set Filter Topology Real
namespace Tidal.Principal
noncomputable section
open Tidal.Frame Axis Particle Tides Spectral Optics
open scoped Matrix Classical

variable {E B : Mat}

def gram (E : Mat) := Eᴴ * E

theorem hermitian (E : Mat) : (gram E)ᴴ = gram E := by
  simp [gram]

theorem special (h : Eᵀ*E = 1) :
    (gram E)ᵀ * gram E = 1 ∧ (gram E).det = 1 := by
  constructor
  · have hf := congrArg Matrix.conjTranspose (mul_eq_one_comm.mp h)
    rw [Matrix.conjTranspose_mul,Matrix.transpose_conjTranspose,Matrix.conjTranspose_one] at hf
    unfold gram
    rw [Matrix.transpose_mul,Matrix.conjTranspose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc
      (Eᵀ),hf,Matrix.mul_one,h]
  · have hf := congrArg Matrix.det h
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one,← sq,sq_eq_one_iff] at hf
    rcases hf with he|he <;> simp [gram,Matrix.det_mul,he]

private theorem second (B : Mat) :
    B.adjugate = B * B - B.trace • B + B.adjugate.trace • 1 := by
  rw [Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

/-- A complex rotation is determined by its skew part and trace off trace −1. -/
theorem cayley (ho : Bᵀ*B = 1) (hd : B.det = 1) :
    (B-Bᵀ)*(B-Bᵀ) = (1+B.trace) • (B+Bᵀ-1-1) := by
  have ha : B.adjugate = Bᵀ := by
    calc
      _ = Bᵀ * B * B.adjugate := by rw [ho,Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc,Matrix.mul_adjugate,hd,one_smul,Matrix.mul_one]
  have hb := second B
  rw [ha,Matrix.trace_transpose] at hb
  have ht := congrArg Matrix.transpose hb
  rw [Matrix.transpose_transpose,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.transpose_smul,Matrix.transpose_smul,Matrix.transpose_one] at ht
  rw [sub_mul, mul_sub, mul_sub,ho,mul_eq_one_comm.mp ho]
  have solve {X Y Z W : Mat} (h : X = Y - Z + W) : Y = X + Z - W := by
    rw [h]
    abel
  rw [solve hb,solve ht]
  module

end
end Tidal.Principal
