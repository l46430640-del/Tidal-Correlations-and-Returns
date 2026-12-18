import Tidal.Cost.Area

open Set Filter Topology Real
namespace Tidal.Cost
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data Flux

open Precision

/-- A three-dimensional real subspace of admissible Hermitian directions. -/
def off (x : Fin 3 → ℝ) : Mat :=
  !![0, ↑(x 0), ↑(x 1); ↑(x 0), 0, ↑(x 2); ↑(x 1), ↑(x 2), 0]

theorem tangent (M : Mat) :
    ∃ D : Mat, Tide D ∧ Dᴴ = D ∧ 0 < power D ∧ Matrix.trace (M*D) = 0 := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun x => Matrix.trace (M * off x)
      map_add' := fun x y => by
        have he : off (x+y) = off x + off y := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [off]
        rw [he,mul_add,Matrix.trace_add]
      map_smul' := fun c x => by
        have he : off (c • x) = c • off x := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [off,Complex.real_smul]
        rw [he,Matrix.mul_smul,Matrix.trace_smul]
        rfl }
  have hn : ¬ Function.Injective f := by
    intro h
    have hi := LinearMap.finrank_le_finrank_of_injective h
    norm_num [Module.finrank_pi,Complex.finrank_real_complex] at hi
  obtain ⟨x,y,h,he⟩ := Function.not_injective_iff.mp hn
  refine ⟨off (x-y),⟨?_,?_⟩,?_,?_,show f (x-y) = 0 by rw [map_sub,h,sub_self]⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [off]
  · simp [off,Matrix.trace,Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [off]
  apply lt_of_le_of_ne (Precision.pos _)
  intro hu
  have ha := vanishes hu.symm
  have h₀ := Matrix.ext_iff.mpr ha 0 1
  have h₁ := Matrix.ext_iff.mpr ha 0 2
  have h₂ := Matrix.ext_iff.mpr ha 1 2
  apply he
  simp [off,sub_eq_zero] at h₀ h₁ h₂
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

end
end Tidal.Cost
