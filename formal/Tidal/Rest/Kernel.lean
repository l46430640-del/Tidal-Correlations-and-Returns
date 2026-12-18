import Tidal.Instant.Launch
import Tidal.Uniqueness.Damped

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

/-! The rest formula has a positive radicand, without a
denominator depending on a small measured velocity. -/

def law (k σ u : ℝ) := -(2-2*σ*k)*u
def mode (k x σ u : ℝ) := (1+σ*x)/2*exp (law k σ u)
def kernel (k x u : ℝ) := √(mode k x 1 u + mode k x (-1) u)
def area (k x u : ℝ) := ∫ w in (0:ℝ)..u, kernel k x w
def integral (k x : ℝ) := limUnder atTop (area k x)

structure Range (k x : ℝ) : Prop where
  k₀ : 0 ≤ k
  k₁ : 2*k ≤ 1
  x₀ : 0 ≤ x
  x₁ : x ≤ 1

variable {k x u σ : ℝ}

theorem continuous_kernel (k x : ℝ) : Continuous (kernel k x) := by
  unfold kernel mode law
  fun_prop

theorem darea (k x u : ℝ) : HasDerivAt (area k x) (kernel k x u) u :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_kernel k x).intervalIntegrable 0 u)
    ((continuous_kernel k x).stronglyMeasurable.stronglyMeasurableAtFilter)
    (continuous_kernel k x).continuousAt

theorem initial (k x : ℝ) : area k x 0 = 0 := by simp [area]

theorem law_bound (h : Range k x) (hσ : |σ| = 1) (hu : 0 ≤ u) :
    law k σ u ≤ -u := by
  have hh := mul_le_mul_of_nonneg_right (abs_le.mp hσ.le).2 h.k₀
  unfold law
  linarith only [mul_le_mul_of_nonneg_right hh hu,mul_le_mul_of_nonneg_right h.k₁ hu]

theorem upper (h : Range k x) (hu : 0 ≤ u) : kernel k x u ≤ exp (-(u/2)) := by
  have ha := exp_le_exp.mpr (law_bound h (by simp : |(1:ℝ)| = 1) hu)
  have hb := exp_le_exp.mpr (law_bound h (by simp : |(-1:ℝ)| = 1) hu)
  unfold kernel mode
  rw [sqrt_le_iff]
  refine ⟨(exp_pos _).le,?_⟩
  rw [sq,← exp_add,show -(u/2)+-(u/2) = -u by ring]
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+x by linarith [h.x₀]),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h.x₁)]

theorem lower (h : Range k x) (hu : 0 ≤ u) : exp (-u) ≤ kernel k x u := by
  apply le_sqrt_of_sq_le
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp (2*k*u))
    (show 0 ≤ 1+x by linarith [h.x₀])
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp (-(2*k*u))) (sub_nonneg.mpr h.x₁)
  have hx := h.k₀
  have hy := h.x₀
  have he : 1 ≤ (1+x)/2*exp (2*k*u)+(1-x)/2*exp (-(2*k*u)) := by
    linarith only [a,b,show 0 ≤ x*k*u by positivity]
  unfold mode
  rw [show law k 1 u = (-u+-u)+2*k*u by unfold law; ring,
      show law k (-1) u = (-u+-u)+-(2*k*u) by unfold law; ring,
      exp_add (-u+-u),exp_add (-u+-u),sq,← exp_add]
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos (-u+-u)).le]

end
end Tidal.Rest
