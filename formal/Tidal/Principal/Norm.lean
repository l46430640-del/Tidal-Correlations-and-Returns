import Tidal.Principal.Polar
import Tidal.Principal.Basis

open Set Filter Topology Real
namespace Tidal.Principal
noncomputable section
open Tidal.Frame Axis Particle Tides Spectral Optics
open scoped Matrix Classical

variable {M E : Mat} {x y z : ℂ}

theorem column (E : Mat) (i : Fin 3) : (gram E i i).re = ∑ k, Complex.normSq (E k i) := by
  simp only [gram,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  simp [Complex.normSq_apply]

theorem projector (E : Mat) (i : Fin 3) :
    Optics.weight (E * (axis i : Mat) * Eᵀ) = (gram E i i).re := by
  have hp (j k) : (E * (axis i : Mat) * Eᵀ) j k = E j i * E k i := by
    simp [axis,Matrix.mul_apply,Matrix.diagonal_apply]
  rw [column,Optics.weight,power]
  simp only [hp,map_mul,← Finset.mul_sum,← Finset.sum_mul,← sq]
  exact sqrt_sq (Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _)

theorem weights (h : Eᵀ * E = 1) (hs : Simple x y z) (hd : M = E * diag x y z * Eᵀ) :
    Optics.weight (pol M x y z) = (gram E 0 0).re ∧
    Optics.weight (pol M y z x) = (gram E 1 1).re ∧
    Optics.weight (pol M z x y) = (gram E 2 2).re := by
  obtain ⟨h₀,h₁,h₂⟩ := diagonal hs
  simp only [hd,rotate h,h₀,h₁,h₂,projector,and_self]

theorem gain_eq (h : Eᵀ * E = 1) (hs : Simple x y z) (hd : M = E * diag x y z * Eᵀ) :
    gain M x y z = (observer E).G^2 := by
  obtain ⟨h₀,h₁,h₂⟩ := weights h hs hd
  have ht := congrArg Complex.re (total E)
  simp [Matrix.trace,Fin.sum_univ_succ,pow_two] at ht
  rw [gain,h₀,h₁,h₂]
  linarith

theorem reverse_gain (E : Mat) : (observer Eᵀ).G = (observer E).G := by
  have hp : power Eᵀ = power E := by
    unfold power
    rw [Finset.sum_comm]
    rfl
  simp [observer,lorentz,hp]

theorem read (h : Eᵀ * E = 1) {low : Bool} (hs : Optics.Star M x y z low) (hd : M = E * diag x y z * Eᵀ) :
    let v := observer E
    (result M low).G = v.G^2 ∧ (result M low).m = 1+2*(v.x^2+v.y^2) := by
  intro v
  rw [hs.read,extract]
  refine ⟨gain_eq h hs.simple hd,?_⟩
  rw [(weights h hs.simple hd).2.2, entries h]
  simp [Boost.spatialPart,v]

def fraction (E : Mat) (i j : Fin 3) := (gram E i j).im / (2*(observer E).G^2)

/-- The three coefficients of the clock are sums of squares even for axial motion. -/
theorem fractions (h : Eᵀ * E = 1) {low : Bool} (hs : Optics.Star M x y z low)
    (hd : M = E * diag x y z * Eᵀ) :
    let d := result M low
    let b := (d.m-1)/(2*d.G)
    b = fraction E 1 2 ^ 2 + fraction E 2 0 ^ 2 ∧
    1 - 1/d.G - b = fraction E 0 1 ^ 2 := by
  have hp := unit h
  have hf : fraction E 1 2 = -(observer E).x/(observer E).G ∧
      fraction E 2 0 = -(observer E).y/(observer E).G ∧
      fraction E 0 1 = -(observer E).b/(observer E).G := by
    have hi (i j) : (gram E i j).im = -(gram E j i).im :=
      congrArg Complex.im (show gram E i j = star (gram E j i) from
        congrArg (fun m => m i j) (hermitian E).symm)
    simp only [fraction,hi 1 2,hi 2 0,hi 0 1,observer]
    constructor
    · ring
    constructor <;> ring
  obtain ⟨hg,hm⟩ := read h hs hd
  have hz := hp.1
  dsimp only
  rw [hf.1,hf.2.1,hf.2.2,hg,hm]
  constructor <;> field_simp
  · ring
  nlinarith [hp.2]

end
end Tidal.Principal
