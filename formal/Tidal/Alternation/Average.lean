import Tidal.Alternation.Past

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation Subsequence
open Deviation (mbit bit median)
open Fresh (spell)
open scoped Classical

variable {A B : Set ℝ}

/-- Uniformly averaging the past parameter restores the Gauss law. -/
theorem average {x : ℝ} (hx : x ∈ I) : (∫ t, kernel t x ∂phase) = 1/2 := by
  let F (t : ℝ) := (1+x)/2 * (t/(1+t*x))
  have h := hx.1
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt F (kernel t x) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hp := ht.1
    have he := hasDerivAt_id' t
    convert! (he.div ((he.mul_const x).const_add 1)
      (by dsimp; positivity)).const_mul ((1+x)/2) using 1
    unfold kernel
    field_simp
    ring
  have hc : ContinuousOn (fun t => kernel t x) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hp := ht.1
    apply ContinuousAt.continuousWithinAt
    unfold kernel
    fun_prop (disch := positivity)
  unfold phase
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num [F]
  field_simp

private theorem integrable (A : Set ℝ) :
    Integrable (fun p : ℝ × ℝ => kernel p.1 p.2) (phase.prod (γ.restrict A)) := by
  have hm : Measurable (fun p : ℝ × ℝ => kernel p.1 p.2) := by unfold kernel; fun_prop
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (show ∀ᵐ t ∂phase, t ∈ J from ae_restrict_mem measurableSet_Ioo),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae ae_gaussMeasure_mem_unit)] with p ht hx
  have h := (test (Ioo_subset_Icc_self ht)).unit (Ioo_subset_Icc_self hx)
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem mixture (A : Set ℝ) : (∫ t, score t A ∂phase) = γ.real A * (1/2) := by
  rw [← smul_eq_mul,← setIntegral_const]
  refine (integral_prod _ (integrable A)).symm.trans ((integral_prod_symm _ (integrable A)).trans ?_)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit] with x hx
  exact average (Ioo_subset_Icc_self hx)

theorem Below.gauss (h : Below A B) : γ.real A ≤ γ.real B := by
  have he : (∫ t, score t A ∂phase) ≤ ∫ t, score t B ∂phase := by
    refine integral_mono_ae (integrable A).integral_prod_left (integrable B).integral_prod_left ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact h t (Ioo_subset_Icc_self ht)
  rw [mixture,mixture] at he
  linarith

end
end Tidal.Alternation
