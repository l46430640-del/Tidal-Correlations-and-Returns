import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Tidal.Spike.Prefix

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Images
noncomputable section
open scoped NNReal

open Real Shadow Polarity
open scoped Classical
variable {a : Train} {r g A : ℕ → ℝ} {f : ℝ → ℝ} {P : ℕ → Prop}
  {B : Set ℝ} {ε c u v w x y d m C : ℝ}

theorem weighted (hu : 0 < u) (hv : u ≤ v) (hf : ContinuousOn f (Icc u v)) :
    IntervalIntegrable (fun x => f x / x) volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hv]
  exact hf.div continuousOn_id fun _ hx => (hu.trans_le hx.1).ne'

theorem constant (hu : 0 < u) (hv : u < v) (c : ℝ) :
    (∫ x in u..v, c / x) = c*(log v-log u) := by
  simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul,
    integral_inv_of_pos hu (hu.trans hv)]
  rw [← div_eq_mul_inv,log_div (hu.trans hv).ne' hu.ne']

theorem local_error (hu : 0 < u) (hv : u < v) (hf : ContinuousOn f (Icc u v))
    (h : ∀ x ∈ Icc u v, |f x-c| ≤ ε) :
    |(∫ x in u..v, f x / x) - c*(log v-log u)| ≤ ε*(log v-log u) := by
  rw [← constant hu hv,← constant hu hv,← intervalIntegral.integral_sub
    (weighted hu hv.le hf) (weighted hu hv.le (f := fun _ => c) continuousOn_const),
    ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hv.le (.of_forall fun x hx => ?_)
    (weighted hu hv.le (f := fun _ => ε) continuousOn_const)
  have hx' := hu.trans hx.1
  rw [Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos hx']
  exact div_le_div_of_nonneg_right (h x ⟨hx.1.le,hx.2⟩) hx'.le

end
end Tidal.Images
