import Tidal.Boost.Frame

open Set Filter Topology Real
namespace Tidal.Boost
noncomputable section
open Turn Tidal.Frame Frame.Axis Particle Tides
open scoped Classical Matrix

/-! Contraction of two bivectors with a common timelike leg
recovers their real inner product. Thus the Lorentz transformation
acts by similarity on the complex Weyl matrix. -/

theorem contraction (p q t : Four) :
    ∑ i, wedge p t i*wedge q t i =
      ((Frame.inner p t*Frame.inner q t-Frame.inner p q*Frame.inner t t : ℝ):ℂ) := by
  apply Complex.ext <;>
    simp [Fin.sum_univ_succ,wedge,Frame.inner,space,plus,minus] <;> ring

variable {v : Velocity} (h : v.unit)
include h

theorem orthogonal : (matrix v)ᵀ * matrix v = 1 := by
  rw [mul_eq_one_comm]
  ext i j : 1
  simp only [Matrix.mul_apply,Matrix.transpose_apply,← electric_pair h,contraction,
    orthonormal h,Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [space,sign]

def rest (r : Polar) (ℓ : ℝ) (v : Velocity) :=
  matrix v * physical r ℓ * (matrix v)ᵀ

theorem measured {r : Polar} (hr : r.valid) (ℓ : ℝ) :
    rest r ℓ v = (((ℓ:ℂ)^2)⁻¹) • observed r.jet (boost v) := by
  have hw : Weyl r.jet = (W r.jet.u r.jet.b).entry :=
    funext fun i => funext fun j => (Polar.equations hr).weyl i j
  rw [rest,physical,hw,transform h (Polar.equations hr),Matrix.mul_smul,Matrix.smul_mul]

theorem index {r : Polar} (hr : r.valid) {ℓ : ℝ} (hl : 0 < ℓ) :
    special (rest r ℓ v) = S r :=
  (change (orthogonal h) _).trans (physical_index hr hl)

end
end Tidal.Boost
