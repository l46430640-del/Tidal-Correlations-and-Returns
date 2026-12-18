import Tidal.Guard.Linear

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical
open Tidal.Precision

/-- The exact distance compensates for the projection loss:
the bound is sharpest for a large boost. -/
theorem budget {a b c t : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (he : a ≤ t/10*(c/√(2*(1+b)))) :
    (2+b)*a ≤ 3/20*t*c := by
  have hs : 2+b ≤ 3/2*√(2*(1+b)) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith
  calc
    _ ≤ (3/2*√(2*(1+b)))*(t/10*(c/√(2*(1+b)))) :=
      (mul_le_mul_of_nonneg_left he (by positivity)).trans
        (mul_le_mul_of_nonneg_right hs (by positivity))
    _ = _ := by field_simp; ring

theorem leeway {x y q f t b : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/100)
    (hx : 0 < x) (hy : 0 ≤ y) (hq : 0 ≤ q) (hf : 0 ≤ f)
    (hs : q ≤ x^2) (hd : q^3 ≤ 6*f^2) (hb : 0 ≤ b)
    (he : (2+b)*(x*y) ≤ 3/20*t*q) :
    2*x*y+y^2 ≤ (t/5)*q ∧ y^2 ≤ t/1000*q ∧ 3*x*y^2+y^3 ≤ t/1000*f := by
  have ha : x*y ≤ 3/40*t*q := by
    linarith [mul_nonneg hb (mul_nonneg hx.le hy)]
  have h₁ : y ≤ x/1000 := by
    apply le_of_mul_le_mul_left _ hx
    linarith [mul_le_mul_of_nonneg_right hu hq,sq_nonneg x]
  have h₂ : q^2 ≤ 3*x*f := by
    apply (sq_le_sq₀ (sq_nonneg q) (by positivity)).mp
    calc
      _ = q*q^3 := by ring
      _ ≤ x^2*(6*f^2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg f)]
  have h₃ : x*y^2 ≤ 27/160000*t*f := by
    apply le_of_mul_le_mul_left _ hx
    calc
      _ = (x*y)^2 := by ring
      _ ≤ (3/40*t*q)^2 := by gcongr
      _ = (3/40)^2*t^2*q^2 := by ring
      _ ≤ (3/40)^2*(t/100)*(3*x*f) := by gcongr; nlinarith
      _ = _ := by ring
  have h₄ : y^2 ≤ t/1000*q := by
    linarith [mul_le_mul_of_nonneg_right h₁ hy,mul_nonneg ht hq]
  refine ⟨by linarith [mul_nonneg ht hq],h₄,?_⟩
  linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg y),mul_nonneg ht hf]

end
end Tidal.Guard
