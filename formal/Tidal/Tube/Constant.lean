import Tidal.Tube.Volume
import Tidal.Tube.Primitive
import Mathlib.Analysis.Complex.ExponentialBounds

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! The coefficient is intrinsic to the two tidal readings and uses
no parameter from the construction of the spacetime. -/

theorem coefficient_eq :
    coefficient = (15+54*log 3-106*log 2)/(36*(log 2)^2) := by
  have hm : coefficient = ∫ x in Ioo (0:ℝ) 1, integrand x := by
    rw [coefficient,Mixing.γ,gaussMeasure,integral_withDensity_eq_integral_toReal_smul
      measurable_gaussWeight.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only [ENNReal.toReal_ofReal (gaussWeight_pos hx.1.le).le,smul_eq_mul]
    exact integrand_eq hx
  rw [hm,setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    evaluate]
  have h₁ : log 9 = 2*log 3 := by rw [show (9:ℝ) = 3^2 by norm_num,log_pow]; norm_num
  have h₂ : log 6 = log 2 + log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num]
    exact log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)
  have h₃ : log 4 = 2*log 2 := by rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
  norm_num [factor,primitive,h₁,h₂,h₃]
  ring

theorem coefficient_decimal :
    coefficient ∈ Ioo (0.04922798:ℝ) 0.04922799 := by
  have ht := log_pos one_lt_two
  have hl := pow_le_pow_left₀ (by norm_num) log_two_gt_d9.le 2
  have hu := pow_le_pow_left₀ ht.le log_two_lt_d9.le 2
  rw [coefficient_eq,mem_Ioo,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  exact ⟨by linarith only [hu,log_two_lt_d9,log_three_gt_d9],
    by linarith only [hl,log_two_gt_d9,log_three_lt_d9]⟩

end
end Tidal.Tube
