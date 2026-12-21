import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Matrix.Spectrum

open Matrix
namespace Tidal.Expansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Some permutation costs at most the doubly stochastic average.
private theorem assignment (D : ι → ι → ℝ) {P : Matrix ι ι ℝ}
    (hp : P ∈ doublyStochastic ℝ ι) :
    ∃ σ : Equiv.Perm ι, ∑ i, D i (σ i) ≤ ∑ i, ∑ j, P i j * D i j := by
  obtain ⟨w,hw,hs,he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hp
  let F : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => ∑ i, ∑ j, M i j * D i j
      map_add' := fun A B => by simp [add_mul,Finset.sum_add_distrib]
      map_smul' := fun r A => by simp [Finset.mul_sum,mul_assoc] }
  have hF (σ : Equiv.Perm ι) : F (σ.permMatrix ℝ) = ∑ i, D i (σ i) := by
    simp [F,Equiv.toPEquiv_apply,ite_mul]
  obtain ⟨σ,_,hσ⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm ι => F (σ.permMatrix ℝ)) Finset.univ_nonempty
  refine ⟨σ,?_⟩
  rw [← hF]
  change _ ≤ F P
  calc
    _ = ∑ τ, w τ • F (σ.permMatrix ℝ) := by rw [← Finset.sum_smul,hs,one_smul]
    _ ≤ ∑ τ, w τ • F (τ.permMatrix ℝ) :=
      Finset.sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left (hσ τ hτ) (hw τ)
    _ = F P := by rw [← he,map_sum]; simp only [map_smul]

/-- Hoffman-Wielandt with an arbitrary orthogonal reference basis. Squaring the entries of
an orthogonal eigenbasis gives the weights of the residuals. -/
theorem compareEigenvalues {M V : Matrix ι ι ℝ} (h : M.IsHermitian)
    (h₁ : V * Vᵀ = 1) (h₂ : Vᵀ * V = 1) (D : ι → ℝ) :
    ∃ σ : Equiv.Perm ι, ∑ i, (h.eigenvalues (σ i) - D i)^2 ≤
      ∑ i, ∑ j, (M i j - (Vᵀ * diagonal D * V) i j)^2 := by
  let R : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hr : R * Rᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose,R] using
      Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hs : Rᵀ * R = 1 := by
    simpa [Matrix.star_eq_conjTranspose,R] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  let U := V * R
  have hu : U * Uᵀ = 1 := by
    rw [show U = V * R from rfl,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc V R,
      hr,Matrix.mul_one,h₁]
  have hv : Uᵀ * U = 1 := by
    rw [show U = V * R from rfl,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Rᵀ Vᵀ,
      h₂,Matrix.mul_one,hs]
  have hp : Matrix.of (fun i j => U i j ^ 2) ∈ doublyStochastic ℝ ι := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ => sq_nonneg _,fun i => ?_,fun j => ?_⟩
    · simpa [Matrix.mul_apply,sq] using congrArg (fun P => P i i) hu
    simpa [Matrix.mul_apply,sq] using congrArg (fun P => P j j) hv
  obtain ⟨σ,hσ⟩ := assignment (fun i j => (h.eigenvalues j - D i)^2) hp
  let A := M - Vᵀ * diagonal D * V
  have ht (B : Matrix ι ι ℝ) : (B * Bᵀ).trace = ∑ i, ∑ j, B i j ^ 2 := by
    simp [trace,Matrix.mul_apply,sq]
  have he (i j) : (V*(A*R)) i j = U i j * (h.eigenvalues j - D i) := by
    have hm (k) : (M * R) k j = h.eigenvalues j * R k j :=
      congrFun (h.mulVec_eigenvectorBasis j) k
    have hv' : V * (A * R) = V * (M * R) - diagonal D * U := by
      simp only [A,U,Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc,h₁,Matrix.one_mul]
    rw [hv',Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_apply]
    simp only [hm]
    rw [show U = V * R from rfl,Matrix.mul_apply,mul_sub,mul_comm (D i)]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨σ,hσ.trans_eq ?_⟩
  change _ = ∑ i, ∑ j, A i j ^ 2
  have ht' : (V*(A*R)*(V*(A*R))ᵀ).trace = (A*Aᵀ).trace := by
    rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc V,trace_mul_cycle,h₂,Matrix.one_mul,
      transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc A R,hr,Matrix.mul_one]
  rw [← ht,← ht',ht]
  simp only [he,mul_pow,Matrix.of_apply]

theorem matchEigenvalues {M : Matrix ι ι ℝ} (h : M.IsHermitian) (D : ι → ℝ) :
    ∃ σ : Equiv.Perm ι, ∑ i, (h.eigenvalues (σ i) - D i)^2 ≤
      ∑ i, ∑ j, (M i j - diagonal D i j)^2 := by
  simpa only [transpose_one,Matrix.one_mul,Matrix.mul_one] using compareEigenvalues (V := 1) h (by simp) (by simp) D

end Tidal.Expansion
