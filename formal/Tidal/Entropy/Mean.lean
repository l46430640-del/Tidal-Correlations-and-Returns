import Tidal.Statistics.Fiber
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Filter Topology Real
namespace Tidal.Entropy
noncomputable section
open BianchiIX MeasureTheory

/-! The mean information per era, without a continued fraction
asymptotics assumption. Substitution in the log integral gives all
moments at once. -/

def h := π^2/(6*log 2)

theorem hpos : 0 < h := by have := log_two_pos; unfold h; positivity

def cost (x : ℝ) := -2*log x
private def term (k : ℕ) (x : ℝ) := -log x*x^k
private def val (k : ℕ) := 1/((k:ℝ)+1)^2

private theorem unsigned : HasSum val (π^2/6) := by
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^2) (g := π^2/6) 1).mpr
    (by simpa using hasSum_zeta_two)
  simpa only [Nat.cast_add,Nat.cast_one] using! h

private theorem alternating : HasSum (fun k : ℕ => (-1:ℝ)^k*val k) (π^2/12) := by
  have ho : HasSum (fun k => val (2*k+1)) (π^2/24) := by
    convert! unsigned.mul_left (1/4:ℝ) using 1
    · ext k
      unfold val
      push_cast
      rw [show (2:ℝ)*k+1+1 = 2*(k+1:ℝ) by ring,mul_pow]
      field_simp
      ring
    ring
  obtain ⟨a,ha⟩ := unsigned.summable.comp_injective (i := fun k : ℕ => 2*k)
    (fun i j hij => by dsimp at hij; omega)
  have he := (HasSum.even_add_odd (f := val) ha ho).unique unsigned
  rw [show π^2/12 = a + -(π^2/24) by linarith]
  apply HasSum.even_add_odd
  · simpa [pow_mul,Function.comp_def] using ha
  simpa [pow_succ,pow_mul] using ho.neg

private theorem moment (k : ℕ) : ∫ x, term k x ∂Tidal.phase = val k := by
  let f (x : ℝ) := x^(k+1)
  let d (x : ℝ) := ((k:ℝ)+1)*x^k
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := 1) (g := log) (f := f) (f' := d)
    (continuous_id.pow _).continuousOn
    (fun x _ => by simpa [f,d] using hasDerivAt_pow (k+1) x)
    (fun x hx => by
      have hp : 0 < x := by simpa using hx.1
      unfold d
      positivity)
  have hf : (fun x => (log ∘ f) x * d x) = fun x => -((k:ℝ)+1)^2*term k x := by
    ext x
    simp only [Function.comp_apply,f,d,log_pow,term]
    push_cast
    ring
  rw [hf,intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,show f 0 = 0 by simp [f],
    show f 1 = 1 by simp [f],integral_log_from_zero,log_one] at he
  unfold val Tidal.phase
  rw [eq_div_iff (by positivity)]
  linarith only [he]

private theorem integral_series :
    (∫ x, (-log x)/(1+x) ∂Tidal.phase) = π^2/12 := by
  let F (k : ℕ) (x : ℝ) := (-1:ℝ)^k*term k x
  have hi (k : ℕ) : Integrable (F k) Tidal.phase := by
    apply Integrable.const_mul
    by_contra hn
    have h := (moment k).symm.trans (integral_undef hn)
    unfold val at h
    exact (by positivity : 0 < 1/((k:ℝ)+1)^2).ne h.symm
  have hn (k : ℕ) : (∫ x, ‖F k x‖ ∂Tidal.phase) = val k := by
    rw [← moment]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 := hx.1
    have hxl := neg_nonneg.mpr (log_nonpos hx0.le hx.2.le)
    have ht : 0 ≤ term k x := mul_nonneg hxl (pow_nonneg hx0.le _)
    simp [F,Real.norm_of_nonneg ht]
  have hs : Summable (fun k => ∫ x, ‖F k x‖ ∂Tidal.phase) := by
    simp_rw [hn]; exact unsigned.summable
  rw [← alternating.tsum_eq]
  have hv (k : ℕ) : (∫ x, F k x ∂Tidal.phase) = (-1:ℝ)^k*val k := by
    unfold F
    rw [integral_const_mul,moment]
  simp_rw [← hv]
  rw [integral_tsum_of_summable_integral_norm hi hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hg := (hasSum_geometric_of_norm_lt_one
    (by rw [norm_neg,Real.norm_of_nonneg hx.1.le]; exact hx.2 : ‖-x‖ < 1)).mul_left (-log x)
  apply Eq.symm
  convert! hg.tsum_eq using 1
  · apply tsum_congr
    intro k
    simp only [F,term,show -x = (-1:ℝ)*x by ring,mul_pow]
    ring
  rw [sub_neg_eq_add,div_eq_mul_inv]

theorem mean : ∫ x, cost x ∂gaussMeasure = h := by
  have hm := measurable_gaussWeight.ennreal_ofReal
  rw [gaussMeasure,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x, (2/log 2)*(-log x/(1+x)) ∂Tidal.phase := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [ENNReal.toReal_ofReal (gaussWeight_pos hx.1.le).le,smul_eq_mul,gaussWeight,cost]
      have := hx.1
      have := log_two_pos
      field_simp
    _ = h := by rw [integral_const_mul,integral_series,h]; ring

theorem integrable_cost : Integrable cost gaussMeasure := by
  by_contra hn
  exact hpos.ne ((integral_undef hn).symm.trans mean)

def sum (x : ℝ) (k : ℕ) := birkhoffSum gaussMap cost k x

theorem typical :
    ∀ᵐ x ∂Tidal.phase, Tendsto (fun k : ℕ => sum x k/k) atTop (𝓝 h) := by
  have ht := pointwise _ _ inferInstance _ ergodic_gaussMap cost integrable_cost
  rw [mean] at ht
  filter_upwards [volume_restrict_absolutelyContinuous_gaussMeasure.ae_le ht] with x hx
  exact hx.congr fun k => by rw [birkhoffAverage,smul_eq_mul,inv_mul_eq_div]; rfl

end
end Tidal.Entropy
