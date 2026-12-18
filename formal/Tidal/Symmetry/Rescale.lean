import Tidal.Symmetry.Measurement
import Tidal.Gauge.Power
import Tidal.Instant.Formula

open Set Filter Topology Real
namespace Tidal.Symmetry
noncomputable section
open Tidal.Frame Tidal.Vacuum Tidal.Weaver
open Axis
open scoped ContDiff Classical

/-! The curvature threshold and the time forecast have opposite
dimensions. Their product, the polarization ratio and the crossing
tests do not depend on the twist units. -/

open Tides Spectral Optics
variable {K x : ℝ} {M : Mat} {a : ℂ}

theorem cutoff (hk : 0 < K) (h : IsScale M x) : IsScale ((K:ℂ)^2 • M) (K*x) := by
  have ha : (K:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk.ne')
  have he : ‖(K:ℂ)^2‖ = K^2 := by simp [norm_pow,Real.norm_eq_abs]
  refine ⟨mul_nonneg hk.le h.nonnegative,?_,?_⟩
  · obtain ⟨z,hz,hl⟩ := h.attains
    exact ⟨_,(scaled ha).mpr hz,by rw [norm_mul,he,hl,mul_pow]⟩
  rintro z
  obtain ⟨u,rfl⟩ : ∃ u, z = (K:ℂ)^2*u := ⟨_,(mul_div_cancel₀ z ha).symm⟩
  rw [scaled ha,norm_mul,he,mul_pow]
  exact fun h' => mul_le_mul_of_nonneg_left (h.largest _ h') (sq_nonneg _)

theorem spectrum {low : Bool} (ha : a ≠ 0) (M : Mat) :
    result (a • M) low = ⟨‖a‖*(result M low).magnitude,(result M low).m,(result M low).G⟩ := by
  by_cases h : Optics.finite M low
  · obtain ⟨x,y,z,h⟩ := h
    rw [h.read,(h.scale ha).read]
    simp only [extract,gain,norm_mul,Optics.scale ha]
  have hu : ¬ Optics.finite (a • M) low := by
    rintro ⟨x,y,z,h'⟩
    have ht := h'.scale (inv_ne_zero ha)
    rw [inv_smul_smul₀ ha] at ht
    exact h ⟨_,_,_,ht⟩
  simp [result,h,hu]

theorem clock (hk : 0 < K) (M : Mat) (low : Bool := false) :
    Instant.prediction ((K:ℂ)^2 • M) low = Instant.prediction M low/K := by
  have ha : (K:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk.ne')
  have he : ‖(K:ℂ)^2‖ = K^2 := by simp [norm_pow,Real.norm_eq_abs]
  simp only [Instant.prediction,Instant.shape,Instant.U,Tides.units ha,spectrum ha,he,
    Instant.unitTime,Instant.ν,dark]
  rw [mul_assoc,mul_comm (K^2),div_mul_eq_div_div,Real.sqrt_div' _ (sq_nonneg _),
    sqrt_sq hk.le,div_mul_eq_mul_div]
  by_cases h : (result M low).m < (result M low).G <;> simp only [h,if_true,if_false]

theorem dials (hk : 0 < K) (M : Mat) :
    special ((K:ℂ)^2 • M) = special M ∧
    balance ((K:ℂ)^2 • M) = balance M ∧
    Instant.prediction ((K:ℂ)^2 • M) = Instant.prediction M/K := by
  refine ⟨Tides.units (pow_ne_zero _ (by exact_mod_cast hk.ne')) _,?_,clock hk M⟩
  rw [← Complex.ofReal_pow,balance_scale M (pow_ne_zero _ hk.ne')]

end
end Tidal.Symmetry
