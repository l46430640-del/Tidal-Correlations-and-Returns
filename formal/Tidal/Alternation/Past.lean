import Tidal.Alternation.Transfer

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation Subsequence
open Deviation (mbit bit median)
open Fresh (spell)
open scoped Classical

open scoped ENNReal

variable {t x : ℝ} {A B : Set ℝ} {a b : Bool}

/-- A comparison for all pasts can be extended through each digit
consistent with the first two bits. -/
def Below (A B : Set ℝ) := ∀ t ∈ I, score t A ≤ score t B

def coefficient (a b : Bool) (t : ℝ) (j : ℕ) :=
  if decide ((if b then 2 else 1 : ℕ) ≤ j) = a then 1/(j+1+t)^2 else 0

private theorem product (ht : t ∈ I) (hx : x ∈ J) (hn : x ≠ median)
    (hb : bit x = b) (a : Bool) (j : ℕ) :
    weight j x * (flag a (branch j x) * kernel t (branch j x)) =
      coefficient a b t j * kernel (branch j t) x := by
  have he : bit (branch j x) = decide ((if b then 2 else 1 : ℕ) ≤ j) := by
    rw [Bool.eq_iff_iff,yes_branch hx,decide_eq_true_eq,firstYes,← hb]
    rcases lt_or_gt_of_ne hn with h|h
    · simp [h,h.le,bit]
    simp [h.not_ge,h.not_gt,bit]
  rw [flag,he,coefficient]
  by_cases he' : decide ((if b then 2 else 1 : ℕ) ≤ j) = a
  · rw [if_pos he',if_pos he',one_mul,transport ht (Ioo_subset_Icc_self hx)]
    have hp := hx.1
    have hq := ht.1
    unfold kernel branch gaussInv
    field_simp
    ring
  simp [he']

private theorem ofReal {f : ℝ → ℝ} (h : Test f) (A : Set ℝ) :
    ENNReal.ofReal (∫ x in A, f x ∂γ) = ∫⁻ x in A, ENNReal.ofReal (f x) ∂γ :=
  ofReal_integral_eq_lintegral_ofReal h.integrable.integrableOn
    (ae_restrict_of_ae (ae_gaussMeasure_mem_unit.mono fun _ hx =>
      (h.unit (Ioo_subset_Icc_self hx)).1))

private theorem expand (ht : t ∈ I) (ha : MeasurableSet A) (hb : ∀ x ∈ A, bit x = b) (a : Bool) :
    ENNReal.ofReal (score t (prepend a A)) =
      ∑' j, ENNReal.ofReal (coefficient a b t j) * ENNReal.ofReal (score (branch j t) A) := by
  have hf := marked (test ht) a
  rw [score,move (test ht) a ha,ofReal (pushed (test ht) a)]
  let g := fun j x => ENNReal.ofReal (weight j x * (flag a (branch j x) * kernel t (branch j x)))
  have hm (j) : Measurable (g j) :=
    ((weight_meas j).mul (hf.meas.comp (branch_meas j))).ennreal_ofReal
  have hn : ∀ᵐ x ∂γ, x ≠ median := by simp [ae_iff]
  trans ∫⁻ x in A, ∑' j, g j x ∂γ
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit] with x hx
    have hi := Ioo_subset_Icc_self hx
    exact ENNReal.ofReal_tsum_of_nonneg (fun j =>
      mul_nonneg (positive hi j).le (hf.unit (branch_mem hi j)).1) (hf.sum hi).summable
  rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
  apply tsum_congr
  intro j
  have hj := test (branch_mem ht j)
  rw [score,ofReal hj,← lintegral_const_mul _ hj.meas.ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit,ae_restrict_of_ae hn,
    ae_restrict_mem ha] with x hx hn ha'
  unfold g
  rw [product ht hx hn (hb _ ha'),ENNReal.ofReal_mul' (hj.unit (Ioo_subset_Icc_self hx)).1]

theorem compare_prepend {r : ℝ} (hr : 0 ≤ r) (h : ∀ t ∈ I, score t A ≤ r*score t B)
    (a : Bool) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ha' : ∀ x ∈ A, bit x = b) (hb' : ∀ x ∈ B, bit x = b) :
    ∀ t ∈ I, score t (prepend a A) ≤ r*score t (prepend a B) := by
  intro t ht
  have hp : 0 ≤ score t (prepend a B) :=
    integral_nonneg_of_ae (ae_restrict_of_ae (ae_gaussMeasure_mem_unit.mono fun _ hx =>
      ((test ht).unit (Ioo_subset_Icc_self hx)).1))
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr hp)).mp
  rw [ENNReal.ofReal_mul hr,expand ht ha ha' a,expand ht hb hb' a,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [mul_left_comm (ENNReal.ofReal r),← ENNReal.ofReal_mul hr]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (h _ (branch_mem ht j))) _

theorem Below.extend (h : Below A B) (a : Bool)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (ha' : ∀ x ∈ A, bit x = b)
    (hb' : ∀ x ∈ B, bit x = b) : Below (prepend a A) (prepend a B) := by
  simpa only [Below,one_mul] using compare_prepend zero_le_one
    (fun t ht => (h t ht).trans_eq (one_mul _).symm) a ha hb ha' hb'

theorem skip (ha : MeasurableSet A) : Below (prepend false (prepend false A))
    (prepend false A) := by
  intro t ht
  have hm := measurable false ha
  rw [score,score,move (test ht) false hm]
  refine integral_mono_ae (pushed (test ht) false).integrable.integrableOn
    (test ht).integrable.integrableOn ?_
  have hn : ∀ᵐ x ∂γ, x ≠ median := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit,ae_restrict_of_ae hn,
    ae_restrict_mem hm] with x hx hn hh
  have he : ¬x ≤ median := fun h => Bool.noConfusion
    (hh.1.symm.trans (show bit x = true from decide_eq_true (h.lt_of_ne hn)))
  rw [zeros hx,if_neg he,add_zero,transport ht (Ioo_subset_Icc_self hx),kernel]
  have := hx.1
  have := ht.1
  norm_num
  gcongr <;> nlinarith [ht.2,hx.1,hx.2]

end
end Tidal.Alternation
