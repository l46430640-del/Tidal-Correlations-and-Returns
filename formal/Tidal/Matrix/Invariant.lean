import Tidal.Matrix.Cross

open Set Filter Topology Real
namespace Tidal.Tides
noncomputable section
open Turn Tidal.Frame Residue Pencil
open scoped Classical

/-! The measured index is obtained from the spacetime curvature,
without choosing or labeling eigenvalues. -/

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def special (W : Mat) := 6*Matrix.trace (W^3)^2/Matrix.trace (W^2)^3

theorem change {U V : Mat} (h : V*U = 1) (A : Mat) :
    special (U*A*V) = special A := by
  have h2 : (U*A*V)^2 = U*A^2*V := by
    simp only [sq,← mul_assoc,show U*A*V*U = U*A from by rw [mul_assoc,h,mul_one]]
  have h3 : (U*A*V)^3 = U*A^3*V := by
    rw [pow_succ,pow_succ A,h2,← mul_assoc,← mul_assoc,mul_assoc (U*A^2),h,mul_one]
    simp only [mul_assoc]
  rw [special,h3,h2,Matrix.trace_mul_cycle,Matrix.trace_mul_cycle U _ V,h,one_mul,one_mul]
  rfl

theorem units {a : ℂ} (ha : a ≠ 0) (A : Mat) : special (a • A) = special A := by
  rw [special,smul_pow,smul_pow,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,special]
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_left_comm]
  exact mul_div_mul_left _ _ (pow_ne_zero _ ha)

def physical (r : Polar) (ℓ : ℝ) : Mat :=
  ((ℓ:ℂ)^2)⁻¹ • Matrix.of (Weyl r.jet)

def A (r : Polar) : Mat := Matrix.of (pencil (data r)).entry

theorem physical_eq {r : Polar} (hr : r.valid) (ℓ : ℝ) :
    physical r ℓ = (((ℓ:ℂ)^2)⁻¹*(phase r/4)) • A r := by
  rw [physical,mul_smul]
  congr 1
  ext i j
  rw [Matrix.of_apply,Polar.tides hr,pencil_eq hr]
  fin_cases i <;> fin_cases j <;> rfl

theorem phase_norm {r : Polar} (hr : r.valid) : ‖phase r‖ = 1 := by
  have h := hr.2.2
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simpa only [pow_two] using! h

theorem phase_ne {r : Polar} (hr : r.valid) : phase r ≠ 0 :=
  norm_ne_zero_iff.mp ((phase_norm hr).trans_ne one_ne_zero)

theorem physical_nonzero {r : Polar} (hr : r.valid) {ℓ : ℝ} (hl : 0 < ℓ) :
    Matrix.trace (physical r ℓ^2) ≠ 0 ↔ quad (data r) ≠ 0 := by
  rw [physical_eq hr,smul_pow,Matrix.trace_smul,smul_eq_mul,A,(invariants _ (trace _)).1]
  simp [hl.ne',phase_ne hr,quad]

theorem physical_index {r : Polar} (hr : r.valid) {ℓ : ℝ} (hl : 0 < ℓ) :
    special (physical r ℓ) = S r := by
  rw [physical_eq hr,units (by simp [phase_ne hr,hl.ne']),special,A,
    (invariants _ (trace _)).1,(invariants _ (trace _)).2,S,index,quad,cubic]
  ring

theorem reversal (r : Input ℂ) :
    let p := {r with J := -r.J, C := -r.C}
    quad p = quad r ∧ cubic p = cubic r := by
  simp only [quad,cubic,pencil,I,J,minor]
  constructor <;> ring

theorem conjugate (W : Mat) :
    special (W.map star) = star (special W) := by
  have he : W.map star = (star W).transpose := rfl
  rw [special,he,← Matrix.transpose_pow,← Matrix.transpose_pow,Matrix.trace_transpose,
    Matrix.trace_transpose,← star_pow,← star_pow]
  simp [special,Matrix.trace,-star_pow]

end
end Tidal.Tides
