import Tidal.Precision.Arbitrary

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical
open Tidal.Precision

/-! The speciality index is homogeneous of degree zero. Keeping
the common linear term controls the error even at small boosts. -/

theorem division {x y : ℂ} {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/100)
    (hy : ‖y‖ ≤ t/5) (hd : ‖2*x-3*y‖ ≤ 19/20*t) :
    1+y ≠ 0 ∧ ‖(1+x)^2/(1+y)^3-1‖ ≤ t := by
  have hx : ‖x‖ ≤ t := by
    have hh := norm_le_norm_sub_add (2*x) (3*y)
    rw [norm_mul,Complex.norm_ofNat,norm_mul,Complex.norm_ofNat] at hh
    linarith
  have h₁ : 99/100 ≤ ‖1+y‖ := by
    linarith [norm_le_norm_add_norm_sub ((1:ℂ)+y) 1,show ‖(1:ℂ)+y-1‖ = ‖y‖ by simp,
      show ‖(1:ℂ)‖ = 1 from norm_one]
  have hh : 0 < ‖1+y‖ := by linarith
  refine ⟨norm_pos_iff.mp hh,?_⟩
  rw [div_sub_one (pow_ne_zero _ (norm_pos_iff.mp hh)),norm_div,norm_pow,
    div_le_iff₀ (by positivity),show (1+x)^2-(1+y)^3 = (2*x-3*y)+x^2-3*y^2-y^3 by ring]
  calc
    _ ≤ ‖2*x-3*y‖+‖x^2‖+‖3*y^2‖+‖y^3‖ :=
      (norm_sub_le ..).trans (add_le_add_left ((norm_sub_le ..).trans
        (add_le_add_left (norm_add_le ..) _)) _)
    _ ≤ 19/20*t+t^2+3*(t/5)^2+(t/5)^3 := by
      rw [norm_mul,norm_pow,norm_pow,norm_pow,Complex.norm_ofNat]
      gcongr
    _ ≤ t*(99/100)^3 := by
      have h₂ : t^2 ≤ t/100 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h₂ ht]
    _ ≤ _ := by gcongr

end
end Tidal.Guard
