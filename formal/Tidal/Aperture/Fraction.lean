import Tidal.Aperture.ArcLength
import Tidal.Aperture.Circle

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Aperture
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage Tides
open scoped Classical
variable {a : Train} {i j : ℕ} {t u v w x y b d c k θ δ : ℝ} {o : Orbit}

def fraction (w u v : ℝ) := length w u v/circle w

theorem ratio_limit (u v : ℝ) : Tendsto (fun w => 2*exp (2*w)*fraction w u v) atTop
    (𝓝 (∫ x in u..v, √(1+x^2))) := by
  have ht := ((length_limit u v).div circumference (by norm_num)).const_mul 4
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] at ht
  apply ht.congr
  intro w
  have he : 2*exp (-w)*exp (-w/2)/exp (w/2) = 2/exp (2*w) := by
    rw [mul_assoc,← exp_add,mul_div_assoc,← exp_sub,show -w+-w/2-w/2 = -(2*w) by ring,
      exp_neg,div_eq_mul_inv]
  rw [Pi.div_apply,fraction,div_div_div_comm,he,div_div_eq_mul_div]
  ring

theorem arc_limit (u v : ℝ) :
    Tendsto (fun w => exp w*(angle w v-angle w u)) atTop (𝓝 (2*(v-u))) := by
  let f := fun ε x : ℝ => 2/(1+(ε*x)^2)
  have hc : Continuous (fun ε => ∫ x in u..v, f ε x) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := f) ?_ u v
    change Continuous (fun p : ℝ × ℝ => f p.1 p.2)
    unfold f
    fun_prop (disch := intro; positivity)
  have ht := (hc.tendsto 0).comp tendsto_exp_neg_atTop_nhds_zero
  rw [show (∫ x in u..v, f 0 x) = 2*(v-u) by
    simp [f]; ring] at ht
  apply ht.congr
  intro w
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := angle w) (f' := jacobian w) (fun x _ => derivative w x)
      ((by unfold jacobian; fun_prop (disch := intro; positivity) :
        Continuous (jacobian w)).intervalIntegrable _ _),← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  change f (exp (-w)) x = exp w * jacobian w x
  unfold f jacobian
  rw [exp_neg]
  field_simp

end
end Tidal.Aperture
