import Tidal.Gauge.Power

open Set Filter Topology Real
namespace Tidal.Principal
noncomputable section
open Tidal.Frame Axis Particle Tides Spectral Optics
open scoped Matrix Classical

variable {M F : Mat} {d : Fin 3 → ℂ} {x y z : ℂ}

private theorem eigenframe (h : ∀ i, Eigen M (d i)) (hd : Function.Injective d) :
    ∃ F : Mat, M * F = F * Matrix.diagonal d ∧ F.det ≠ 0 := by
  choose v hn hv using fun i => Matrix.exists_mulVec_eq_zero_iff.mpr (h i)
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at hv
  let F : Mat := Matrix.of fun i j => v j i
  refine ⟨F,?_,?_⟩
  · ext i j
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrFun (hv j).symm i
  · apply ((Matrix.isUnit_iff_isUnit_det F).mp _).ne_zero
    apply Matrix.linearIndependent_cols_iff_isUnit.mp
    exact Module.End.eigenvectors_linearIndependent' M.toLin' d hd v fun i =>
      ⟨Module.End.mem_eigenspace_iff.mpr (hv i).symm,hn i⟩

theorem rigid (hd : Function.Injective d)
    (hc : M * Matrix.diagonal d = Matrix.diagonal d * M) :
    M = Matrix.diagonal (fun i => M i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  rw [Matrix.diagonal_apply_ne _ hij]
  have e := congrArg (fun P => P i j) hc
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (d i)] at e
  exact (mul_eq_mul_left_iff.mp e).resolve_left (hd.ne (Ne.symm hij))

private theorem pairings (hs : Mᵀ = M) (hd : Function.Injective d)
    (hf : M * F = F * Matrix.diagonal d) :
    Fᵀ*F = Matrix.diagonal (fun i => (Fᵀ*F) i i) := by
  have he := congrArg Matrix.transpose hf
  rw [Matrix.transpose_mul,Matrix.transpose_mul,hs,Matrix.diagonal_transpose] at he
  have hc : Fᵀ*F * Matrix.diagonal d = Matrix.diagonal d * (Fᵀ*F) := by
    rw [Matrix.mul_assoc,← hf,← Matrix.mul_assoc,he,Matrix.mul_assoc]
  exact rigid hd hc

theorem distinct (hp : Simple x y z) : Function.Injective ![x,y,z] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hp.xy,hp.xz,hp.yz,hp.xy.symm,hp.xz.symm,hp.yz.symm]

theorem basis (hs : Mᵀ = M) (h : Spectrum M x y z) (hp : Simple x y z) :
    ∃ E : Mat, Eᵀ*E = 1 ∧ M = E * diag x y z * Eᵀ := by
  let d := ![x,y,z]
  have hd : Function.Injective d := distinct hp
  have hv (i : Fin 3) : Eigen M (d i) := (h _).mpr (by fin_cases i <;> simp [d])
  obtain ⟨F,hf,hdet⟩ := eigenframe hv hd
  have ha := pairings hs hd hf
  have hn : (Fᵀ * F).det ≠ 0 := by
    rw [Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero hdet hdet
  rw [ha,Matrix.det_diagonal,Finset.prod_ne_zero_iff] at hn
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq ((Fᵀ*F) i i)⁻¹ (by decide : 0 < 2)
  let E := F * Matrix.diagonal r
  have he : Eᵀ * E = 1 := by
    unfold E
    rw [Matrix.transpose_mul,Matrix.diagonal_transpose,← Matrix.mul_assoc,Matrix.mul_assoc
      (Matrix.diagonal r),ha]
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.one_apply,Matrix.diagonal_apply]
    split_ifs with hij
    · subst j
      rw [mul_right_comm,← sq,hr,inv_mul_cancel₀ (hn i (Finset.mem_univ i))]
    · ring
  refine ⟨E,he,?_⟩
  have hc : M * E = E * diag x y z := by
    unfold E
    change _ = _ * Matrix.diagonal d
    rw [← Matrix.mul_assoc,hf,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  rw [← hc,Matrix.mul_assoc,mul_eq_one_comm.mp he,Matrix.mul_one]

end
end Tidal.Principal
