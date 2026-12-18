import Tidal.Boost.Orthogonal
import Tidal.Spectrum.Gaps

open Set Filter Topology Real
namespace Tidal.Optics
noncomputable section
open Turn Tidal.Frame Tides Particle Spectral Residue
open scoped Matrix Classical

/-! Lagrange projectors. We do not normalize any individual
eigenvector, even when the condition number becomes very large. -/

abbrev Three (F : Type) := Matrix (Fin 3) (Fin 3) F

variable {F : Type} [Field F] {M U V : Three F} {x y z c : F}

def pol (M : Three F) (x y z : F) :=
  ((x-y)*(x-z))⁻¹ • ((M-y • 1)*(M-z • 1))

theorem flip (M : Three F) (x y z : F) : pol M x y z = pol M x z y := by
  have he : (M-y • 1)*(M-z • 1) = (M-z • 1)*(M-y • 1) := by
    simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,smul_smul]
    rw [mul_comm y z]
    abel
  rw [pol,pol,he,mul_comm (x-y)]

theorem rotate (h : V*U = 1) (M : Three F) (x y z : F) :
    pol (U*M*V) x y z = U*pol M x y z*V := by
  have hc (a : F) : U*M*V-a • 1 = U*(M-a • 1)*V := by
    rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,mul_eq_one_comm.mp h]
  rw [pol,pol,hc,hc,Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  simp only [mul_assoc]
  rw [← mul_assoc V U,h,one_mul]

theorem scale (hc : c ≠ 0) (M : Three F) (x y z : F) :
    pol (c • M) (c*x) (c*y) (c*z) = pol M x y z := by
  rw [pol,pol,← mul_sub,← mul_sub,← smul_smul,← smul_smul,← smul_sub,← smul_sub,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul]
  congr 1
  rw [mul_mul_mul_comm c _ c, mul_inv_rev,mul_assoc,mul_assoc _ _ (c*c),inv_mul_cancel₀ (mul_ne_zero hc hc),mul_one]

theorem on_vector {v : Fin 3 → F} {a : F} (h : M *ᵥ v = a • v) (x y z : F) :
    pol M x y z *ᵥ v = (((x-y)*(x-z))⁻¹*((a-y)*(a-z))) • v := by
  have hf (c : F) : (M-c • 1) *ᵥ v = (a-c) • v := by
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,h,sub_smul]
  rw [pol,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hf,Matrix.mulVec_smul,hf,smul_smul,smul_smul]
  rw [mul_assoc _ _ (a-y),mul_comm (a-z)]

theorem projects (hs : Simple x y z) {u v w : Fin 3 → F}
    (hu : M *ᵥ u = x • u) (hv : M *ᵥ v = y • v) (hw : M *ᵥ w = z • w) :
    pol M x y z *ᵥ u = u ∧ pol M x y z *ᵥ v = 0 ∧ pol M x y z *ᵥ w = 0 := by
  rw [on_vector hu,on_vector hv,on_vector hw,inv_mul_cancel₀
    (mul_ne_zero (sub_ne_zero.mpr hs.xy) (sub_ne_zero.mpr hs.xz))]
  simp

def diag (x y z : F) : Three F := Matrix.diagonal ![x,y,z]
def axis (k : Fin 3) : Three F := Matrix.diagonal (fun i => if i = k then 1 else 0)

theorem diagonal (hs : Simple x y z) :
    pol (diag x y z) x y z = axis 0 ∧ pol (diag x y z) y z x = axis 1 ∧
    pol (diag x y z) z x y = axis 2 := by
  have hp {u v w : F} (hu : u ≠ v) (hv : u ≠ w) :
      ((u-v)*(u-w))⁻¹*((u-v)*(u-w)) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv))
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [-mul_inv_rev,pol,axis,diag,Matrix.diagonal_apply,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,
      hp hs.xy hs.xz,hp hs.yz hs.xy.symm,hp hs.xz.symm hs.yz.symm]

end
end Tidal.Optics
