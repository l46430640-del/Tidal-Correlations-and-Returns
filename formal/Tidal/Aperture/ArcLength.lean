import Tidal.Aperture.HalfAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Aperture
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage Tides
open scoped Classical
variable {a : Train} {i j : ℕ} {t u v w x y b d c k θ δ : ℝ} {o : Orbit}

/-- Exact Jacobian of the angular blow-up. -/
def jacobian (w u : ℝ) := 2*exp (-w)/(1+(exp (-w)*u)^2)
def density (ε u : ℝ) := √(1+u^2)/√(1+(ε*u)^2)^3
def length (w u v : ℝ) := ∫ θ in angle w u..angle w v, root w θ

theorem derivative (w u : ℝ) : HasDerivAt (angle w) (jacobian w u) u := by
  convert! (((hasDerivAt_id' u).const_mul (exp (-w))).arctan.const_mul 2) using 1
  unfold jacobian
  ring

theorem change (w u : ℝ) : root w (angle w u) * jacobian w u =
    2 * exp (-w) * exp (-w/2) * density (exp (-w)) u := by
  have hq : 0 < 1+(exp (-w)*u)^2 := by positivity
  have hs := Real.sq_sqrt hq.le
  rw [root,shape,sqrt_div (by positivity),sqrt_mul (exp_pos _).le,← exp_half,jacobian,density]
  have hv := sqrt_pos.mpr hq
  generalize 1+(exp (-w)*u)^2 = b at hs hv hq ⊢
  field_simp
  exact hs

theorem length_eq (w u v : ℝ) :
    length w u v =
      2 * exp (-w) * exp (-w/2) * ∫ x in u..v, density (exp (-w)) x := by
  have hc : Continuous (angle w) := continuous_iff_continuousAt.mpr fun y =>
    (derivative w y).continuousAt
  rw [length,← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    hc.continuousOn (fun x _ => derivative w x)
    (fun _ _ => by unfold jacobian; positivity),← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ => change w x

theorem length_limit (u v : ℝ) :
    Tendsto (fun w => length w u v/(2*exp (-w)*exp (-w/2))) atTop
      (𝓝 (∫ x in u..v, √(1+x^2))) := by
  have hc : Continuous (fun ε => ∫ x in u..v, density ε x) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := density) ?_ u v
    change Continuous (fun p : ℝ × ℝ => density p.1 p.2)
    unfold density
    fun_prop (disch := intro; positivity)
  have ht := (hc.tendsto 0).comp tendsto_exp_neg_atTop_nhds_zero
  apply Tendsto.congr _ (show Tendsto (fun w => ∫ x in u..v, density (exp (-w)) x)
    atTop (𝓝 (∫ x in u..v, √(1+x^2))) by simpa [density] using! ht)
  intro w
  rw [length_eq,mul_div_cancel_left₀ _ (by positivity)]

end
end Tidal.Aperture
