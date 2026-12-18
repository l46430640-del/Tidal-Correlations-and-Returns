import Tidal.Principal.Skew

open Set Filter Topology Real
namespace Tidal.Principal
noncomputable section
open Tidal.Frame Axis Particle Tides Spectral Optics
open scoped Matrix Classical

open Boost
variable {E : Mat}

private def spin (v : Velocity) : Mat :=
  Matrix.of fun i j => ⟨0, 2*cross v i j⟩

private theorem spin_eq (v : Velocity) : matrix v - (matrix v)ᵀ = spin v := by
  ext i j
  apply Complex.ext
  · simp [Boost.matrix,spin,eq_comm]
    ring
  · fin_cases i <;> fin_cases j <;> simp [Boost.matrix,spin,cross] <;> ring

private theorem diagonal_entry (v : Velocity) (i : Fin 3) :
    ((1 + (v.G:ℂ) • spin v + (1/2:ℂ) • (spin v * spin v)) i i).re =
    1 + 2*(v.x^2+v.y^2+v.b^2-(spatialPart v i)^2) := by
  fin_cases i <;> simp [spin,cross,spatialPart,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem entries (h : Eᵀ*E = 1) (i : Fin 3) :
    let v := observer E
    (gram E i i).re = 1 + 2*(v.x^2+v.y^2+v.b^2-(spatialPart v i)^2) := by
  rw [reconstruction h,spin_eq]
  exact diagonal_entry _ _

theorem unit (h : Eᵀ*E = 1) : (observer E).unit := by
  refine ⟨(square E).1,?_⟩
  have ht := congrArg Complex.re (total E)
  simp [Matrix.trace,Fin.sum_univ_succ,entries h,spatialPart,pow_two] at ht
  linarith

private theorem action (v : Velocity) :
    matrix v * spin v = (v.G:ℂ) • spin v + (1/2:ℂ) • (spin v * spin v) := by
  ext i j
  apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp [Boost.matrix,spin,cross,spatialPart,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem polar (h : Eᵀ*E = 1) :
    gram E = matrix (observer E) * matrix (observer E) := by
  rw [reconstruction h,spin_eq,add_assoc,← action,← spin_eq,mul_sub,
    mul_eq_one_comm.mp (Boost.orthogonal (unit h))]
  abel

theorem decomposition (h : Eᵀ * E = 1) :
    ∃ R : Mat, Gauge.Rotation R ∧ E = R * matrix (observer E) := by
  let P := matrix (observer E)
  have hp : Pᵀ * P = 1 := Boost.orthogonal (unit h)
  let R := E * Pᵀ
  refine ⟨R,?_,by rw [show R = E * Pᵀ from rfl,Matrix.mul_assoc,hp,Matrix.mul_one]⟩
  have ho : Rᵀ * R = 1 := by
    rw [show R = E * Pᵀ from rfl, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc, Matrix.mul_assoc P, h, Matrix.mul_one,mul_eq_one_comm.mp hp]
  have ht : Pᵀᴴ = Pᵀ := by
    rw [Matrix.transpose_conjTranspose,← Matrix.conjTranspose_transpose,
      show Pᴴ = P from self_adjoint _]
  have hg : Rᴴ * R = 1 := by
    unfold R
    rw [Matrix.conjTranspose_mul,ht,← Matrix.mul_assoc,Matrix.mul_assoc Pᵀ,
      ← gram,polar h]
    change Pᵀ * (P * P) * Pᵀ = 1
    rw [← Matrix.mul_assoc,hp,Matrix.one_mul,mul_eq_one_comm.mp hp]
  refine ⟨ho,?_⟩
  calc
    _ = Rᴴ * (R * Rᵀ) := by rw [mul_eq_one_comm.mp ho,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,hg,Matrix.one_mul]

theorem recover {v : Velocity} (h : v.unit) : observer (matrix v) = v := by
  have hb : gram (matrix v) =
      1 + (v.G:ℂ) • spin v + (1/2:ℂ) • (spin v * spin v) := by
    rw [gram,self_adjoint,add_assoc,← action,← spin_eq,mul_sub,
      mul_eq_one_comm.mp (Boost.orthogonal h)]
    abel
  have hg : lorentz (matrix v) = v.G := by
    have ht := congrArg Complex.re (total (matrix v))
    rw [hb] at ht
    simp only [Matrix.trace,Matrix.diag_apply,Complex.add_re,Complex.re_sum,diagonal_entry] at ht
    simp [Fin.sum_univ_succ,spatialPart,pow_two] at ht
    change (observer (matrix v)).G = _
    nlinarith [(square (matrix v)).1,h.1,h.2]
  have hz := h.1
  rw [observer,hb,hg]
  simp [spin,cross,Matrix.mul_apply,Fin.sum_univ_succ]
  field_simp

end
end Tidal.Principal
