import Tidal.Focus.Watch
import Tidal.Causal.Barrier

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

private theorem support {p q u v : ℝ} (ht : 0 ≤ t) (h : u^2+v^2 ≤ t^2) :
    p*u + q*v ≤ √(p^2+q^2)*t := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ p^2+q^2 by positivity),
    sq_nonneg (p*v-q*u)]

theorem chord (ht : AbsolutelyContinuousOnInterval T a b)
    (hx : AbsolutelyContinuousOnInterval x a b) (hτ : AbsolutelyContinuousOnInterval τ a b)
    (hab : a ≤ b) (h : ∀ᵐ t : ℝ, t ∈ Icc a b → 0 ≤ deriv T t ∧
      (deriv x t/C)^2 + (deriv τ t/N)^2 ≤ (deriv T t)^2) :
    ((x b-x a)/C)^2 + ((τ b-τ a)/N)^2 ≤ (T b-T a)^2 := by
  have mul (q c z : ℝ) : q/c*z = q*(z/c) := by ring
  let u := (x b-x a)/C
  let v := (τ b-τ a)/N
  let w := √(u^2+v^2)
  have hg := hx.intervalIntegrable_deriv.const_mul (u/C)
  have hf := hτ.intervalIntegrable_deriv.const_mul (v/N)
  have hd := ht.intervalIntegrable_deriv.const_mul w
  have hi : (fun t => u/C*deriv x t + v/N*deriv τ t) ≤ᵐ[volume.restrict (Icc a b)]
      (fun t => w*deriv T t) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [h] with t hh hy
    have hv := hh hy
    rw [mul u C,mul v N]
    exact support hv.1 hv.2
  have he := intervalIntegral.integral_mono_ae_restrict hab (hg.add hf) hd hi
  rw [intervalIntegral.integral_add hg hf,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    ht.integral_deriv_eq_sub,hx.integral_deriv_eq_sub,hτ.integral_deriv_eq_sub,
    mul u C,mul v N] at he
  change u*u+v*v ≤ w*(T b-T a) at he
  have hw : w^2 = u^2+v^2 := sq_sqrt (by positivity)
  change u^2+v^2 ≤ _
  nlinarith only [he,hw,sq_nonneg (T b-T a-w)]

end
end Tidal.Paths
