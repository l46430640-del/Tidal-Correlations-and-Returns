import Tidal.Aperture.HalfAngle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Aperture
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage Tides
open scoped Classical
variable {a : Train} {i j : ℕ} {t u v w x y b d c k θ δ : ℝ} {o : Orbit}

def hemisphere (ε θ : ℝ) := √(sin (θ/2)^2+(ε*cos (θ/2))^2)
def circle (w : ℝ) := ∫ θ in (0:ℝ)..2*π, root w θ

theorem fraction_eq (w θ : ℝ) : root w θ / exp (w/2) = hemisphere (exp (-w)) θ := by
  rw [root,exp_half,← sqrt_div (cone_pos ..).le,hemisphere]
  congr 1
  have he : cos θ = cos (θ/2)^2-sin (θ/2)^2 := by
    have hi := cos_two_mul (θ/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at hi
    linarith [sin_sq_add_cos_sq (θ/2)]
  rw [cone,he,Real.sinh_eq,Real.cosh_eq,exp_neg]
  field_simp
  linear_combination -(exp w^2+1)*sin_sq_add_cos_sq (θ/2)

theorem full : (∫ θ in (0:ℝ)..2*π, hemisphere 0 θ) = 4 := by
  have he : (∫ θ in (0:ℝ)..2*π, hemisphere 0 θ) = ∫ θ in (0:ℝ)..2*π, sin (θ/2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by positivity : 0 ≤ 2*π)] at hx
    simp only [hemisphere,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
    exact Real.sqrt_sq (sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2]))
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => -2*cos (θ/2))
    (fun x _ => ?_) ((by fun_prop : Continuous (fun θ => sin (θ/2))).intervalIntegrable _ _)]
  · norm_num
  convert! (((hasDerivAt_id' x).div_const 2).cos.const_mul (-2)) using 1
  ring

theorem circumference : Tendsto (fun w => circle w / exp (w/2)) atTop (𝓝 4) := by
  have hc : Continuous (fun ε => ∫ θ in (0:ℝ)..2*π, hemisphere ε θ) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := hemisphere) ?_ 0 (2*π)
    change Continuous (fun p : ℝ × ℝ => hemisphere p.1 p.2)
    unfold hemisphere
    fun_prop
  have ht := (hc.tendsto 0).comp tendsto_exp_neg_atTop_nhds_zero
  rw [full] at ht
  apply ht.congr
  intro w
  rw [circle,← intervalIntegral.integral_div]
  exact intervalIntegral.integral_congr fun θ _ => (fraction_eq w θ).symm

end
end Tidal.Aperture
