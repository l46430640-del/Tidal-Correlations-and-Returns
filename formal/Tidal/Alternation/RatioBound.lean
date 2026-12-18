import Tidal.Spelling.Peak

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation Subsequence
open Deviation (mbit bit median)
open Spelling (alternating peak)
open scoped Classical

variable {t : ℝ}

theorem base_score (ht : t ∈ I) :
    score t (stroke 1) = median/(1+t*median)/(2*log 2) := by
  let F (x : ℝ) := x/(1+t*x)/(2*log 2)
  let g (x : ℝ) := 1/(1+t*x)^2/(2*log 2)
  have hv := ht.1
  have hp := mark.1
  have hl := log_two_pos
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) median) : HasDerivAt F (g x) x := by
    rw [uIcc_of_le hp.le] at hx
    have hu := hx.1
    have he := hasDerivAt_id' x
    convert! (he.div ((he.const_mul t).const_add 1) (by dsimp; positivity)).div_const (2*log 2)
      using 1
    unfold g
    field_simp
    ring
  have hc : ContinuousOn g (uIcc (0:ℝ) median) := by
    rw [uIcc_of_le hp.le]
    intro x hx
    have hu := hx.1
    apply ContinuousAt.continuousWithinAt
    unfold g
    fun_prop (disch := positivity)
  have he : stroke 1 = Iio median := by
    ext x
    change (∀ i < 1, letter x i = alternating i) ↔ x < median
    simp [letter,alternating,bit]
  rw [score,he,← integral_indicator measurableSet_Iio]
  have hm := measurable_gaussWeight.ennreal_ofReal
  rw [γ,gaussMeasure,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x, (Ioo 0 median).indicator g x ∂phase := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hi := hx.1
      rw [ENNReal.toReal_ofReal (gaussWeight_pos hi.le).le,smul_eq_mul]
      by_cases h : x < median
      · rw [indicator_of_mem (show x ∈ Iio median from h),
          indicator_of_mem (show x ∈ Ioo (0:ℝ) median from ⟨hi,h⟩),gaussWeight,kernel]
        unfold g
        field_simp
      simp [h]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioo,phase,Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_right mark.2.1.le),← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hp.le,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          hc.intervalIntegrable]
      simp [F]

theorem envelope (ht : t ∈ I) (k : ℕ) :
    score t (stroke (k+1)) ≤ score 0 (stroke (k+1)) ∧
    score 0 (stroke (k+1)) ≤ (1+t*median)^2*score t (stroke (k+1)) := by
  have h0 := test (by simp [I] : (0:ℝ) ∈ I)
  have hp : ∀ᵐ x ∂γ.restrict (stroke (k+1)), 0 ≤ x ∧ x < median := by
    filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit,
      ae_restrict_mem (stroke_meas (k+1))] with x hx hh
    have hi : bit x = true := hh 0 (by omega)
    exact ⟨hx.1.le,of_decide_eq_true hi⟩
  have h := ht.1
  unfold score
  constructor
  · apply integral_mono_ae (test ht).integrable.integrableOn h0.integrable.integrableOn
    filter_upwards [hp] with x hx
    have hx' := hx.1
    simp only [kernel,zero_mul,add_zero,one_pow,div_one]
    exact div_le_self (by positivity) (one_le_pow₀ (by simp [mul_nonneg h hx']))
  rw [← integral_const_mul]
  apply integral_mono_ae h0.integrable.integrableOn ((test ht).integrable.integrableOn.const_mul _)
  filter_upwards [hp] with x hx
  have hi := hx.1
  have hj := hx.2.le
  simp only [kernel,zero_mul,add_zero,one_pow,div_one]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ ((1+t*x)^2)]
  gcongr

theorem prefix_bound {r : ℝ} (hr : 0 ≤ r) (i j : ℕ)
    (h : ∀ t ∈ I, score t (stroke (i+1)) ≤ r*score t (stroke (j+1))) (k : ℕ) :
    ∀ t ∈ I, score t (stroke (i+k+1)) ≤ r*score t (stroke (j+k+1)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show i+k.succ+1 = i+k+2 by omega,show j+k.succ+1 = j+k+2 by omega,
      recurrence,recurrence (j+k)]
    have he := compare_prepend (b := true) hr ih false (stroke_meas _) (stroke_meas _)
      (first true (i+k)).2 (first true (j+k)).2
    exact compare_prepend (b := false) hr he true (measurable _ (stroke_meas _))
      (measurable _ (stroke_meas _)) (fun _ hx => hx.1) (fun _ hx => hx.1)

end
end Tidal.Alternation
