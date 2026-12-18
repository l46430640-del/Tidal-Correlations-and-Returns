import Tidal.Optics.Read

open Set Filter Topology Real
namespace Tidal.Optics
noncomputable section
open Turn Tidal.Frame Tides Particle Spectral Residue
open scoped Matrix Classical

/-! In the light limit the normalized boost has rank one.
It annihilates the longitudinal projector. A transverse gap
produces the same squared electric and magnetic amplitudes. -/

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {σ : R}

def plane (σ : R) : Three (Z R) := !![1, -unit 0 σ, 0; unit 0 σ, 1, 0; 0,0,0]

def wave (σ : R) (x : Z R) : Three (Z R) :=
  !![x,unit 0 σ*x,0; unit 0 σ*x,-x,0; 0,0,0]

theorem imaginary (h : σ^2 = 1) : (unit 0 σ)^2 = -1 := by
  rw [sq]
  apply QuadraticAlgebra.ext <;> simp [Tides.unit,← sq σ,h] <;> rfl

theorem sheet (h : σ^2 = 1) (x y z : Z R) :
    plane σ * diag x y z * (plane σ)ᵀ = wave σ (x-y) := by
  have he := imaginary h
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [plane,diag,wave,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.vecMul_diagonal] <;>
    first | ring1 | linear_combination x*he | linear_combination y*he

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem components (h : σ^2 = 1) (x : Z R) :
    (∑ i, ∑ j, ((wave σ x) i j).re^2) = 2*ns x ∧
    (∑ i, ∑ j, ((wave σ x) i j).im^2) = 2*ns x := by
  simp [Fin.sum_univ_succ,wave,Tides.unit,ns_eq,mul_pow,h]
  constructor <;> ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem total_wave (h : σ^2 = 1) (x : Z R) :
    total (wave σ x) = 4*ns x := by
  unfold total
  simp only [ns_eq,Finset.sum_add_distrib]
  rw [(components h x).1,(components h x).2]
  rw [ns_eq]; ring

theorem weights (h : σ^2 = 1) :
    total (plane σ * axis 0 * (plane σ)ᵀ) = 2^2 ∧
    total (plane σ * axis 1 * (plane σ)ᵀ) = 2^2 ∧
    total (plane σ * axis 2 * (plane σ)ᵀ) = 0^2 := by
  have hx : (axis 0 : Three (Z R)) = diag 1 0 0 := by
    apply congrArg Matrix.diagonal; funext i; fin_cases i <;> simp
  have hy : (axis 1 : Three (Z R)) = diag 0 1 0 := by
    apply congrArg Matrix.diagonal; funext i; fin_cases i <;> simp
  have hz : (axis 2 : Three (Z R)) = diag 0 0 1 := by
    apply congrArg Matrix.diagonal; funext i; fin_cases i <;> simp
  rw [hx,hy,hz,sheet h,sheet h,sheet h,total_wave h,total_wave h,total_wave h]
  norm_num [ns_eq]

end
end Tidal.Optics
