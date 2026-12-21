import Tidal.Balance.Critical
import Tidal.Science.Process

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Entropy (digit)

def longEra (m : ℕ) := {x | m+1 ≤ digit x 0}
def after (m : ℕ) (S : Set ℝ) := longEra m ∩ gaussMap ⁻¹' S
def selectLong (m : ℕ) := (longEra m).indicator (fun _ => (1:ℝ))

variable {x : ℝ} {S : Set ℝ} {m : ℕ}

theorem long_meas (m : ℕ) : MeasurableSet (longEra m) :=
  measurableSet_le measurable_const (Entropy.mdigit _)

theorem after_meas (m : ℕ) (hS : MeasurableSet S) : MeasurableSet (after m S) :=
  (long_meas m).inter (measurable_gaussMap hS)

theorem select_test (m : ℕ) : Test (selectLong m) := by
  refine ⟨measurable_const.indicator (long_meas _),fun x _ => ?_⟩
  simp only [selectLong,indicator]
  split <;> simp [I]

theorem selection (hx : x ∈ J) (m : ℕ) : P (selectLong m) x = tail m x := by
  let f (j : ℕ) := weight j x * selectLong m (branch j x)
  have hb (j) : digit (branch j x) 0 = j+1 := by
    have := hx.1
    rw [digit,Function.iterate_zero_apply,branch,gaussInv,one_div_one_div,
      Nat.floor_eq_iff (by positivity)]
    push_cast
    constructor <;> linarith [hx.2]
  have hz : ∑ j ∈ Finset.range m, f j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hh : ¬ m+1 ≤ j+1 := by have := Finset.mem_range.mp hj; omega
    simp only [f,selectLong,indicator,longEra,mem_ofPred_eq,hb,if_neg hh,mul_zero]
  have he (i) : f (i+m) = weight (i+m) x := by
    have hh : m+1 ≤ i+m+1 := by omega
    simp only [f,selectLong,indicator,longEra,mem_ofPred_eq,hb,if_pos hh,mul_one]
  have ha : ∑ j ∈ Finset.range m, weight j x = 1-tail m x := by
    simp only [weight,Finset.sum_range_sub']
    have := hx.1
    rw [show tail 0 x = 1 by simp [tail,ne_of_gt (show 0 < 1+x by positivity)]]
  have hh := Ioo_subset_Icc_self hx
  have ht := Mixing.total hh
  have ht' : HasSum f (P (selectLong m) x) := (select_test m).sum hh
  have hu := ht.summable.sum_add_tsum_nat_add m
  have hv := ht'.summable.sum_add_tsum_nat_add m
  rw [ha,ht.tsum_eq] at hu
  simp only [hz,he,ht'.tsum_eq] at hv
  linarith only [hu,hv]

theorem after_law (m : ℕ) (hs : MeasurableSet S) :
    γ.real (after m S) = ∫ x in S, P (selectLong m) x ∂γ := by
  rw [← dual (select_test m) hs,selectLong,setIntegral_indicator (long_meas m),inter_comm,
    setIntegral_const,smul_eq_mul,mul_one]
  rfl

/-- After a very long era, the phase distribution tends to uniform
length. The estimate holds for every measurable continuation test. -/
theorem after_bounds (m : ℕ) (hs : MeasurableSet S) :
    (m+1:ℝ)*γ.real (after m S) ∈
      Icc ((m+1:ℝ)/(m+1+1)*(phase.real S/log 2)) (phase.real S/log 2) := by
  have hf := ((select_test m).image.integrable).integrableOn (s := S)
  have hk := (test (by simp [I] : (0:ℝ) ∈ I)).integrable.integrableOn (s := S)
  have he : phase.real S/log 2 = 2*score 0 S := by
    rw [Alternation.length hs]
    ring
  rw [he,mul_left_comm,← mul_assoc,score,after_law m hs,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul]
  constructor
  · refine integral_mono_ae (hk.const_mul _) (hf.const_mul _) ?_
    filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit] with x hx
    rw [selection hx,tail,kernel]
    have := hx.1
    simp only [zero_mul,add_zero,one_pow,div_one]
    field_simp
    linarith [hx.2]
  refine integral_mono_ae (hf.const_mul _) (hk.const_mul _) ?_
  filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit] with x hx
  rw [selection hx,tail,kernel]
  have := hx.1
  simp only [zero_mul,add_zero,one_pow,div_one]
  field_simp
  linarith

theorem after_limit (hs : MeasurableSet S) :
    Tendsto (fun m : ℕ => (m+1:ℝ)*γ.real (after m S)) atTop (𝓝 (phase.real S/log 2)) := by
  have ht := ((tendsto_natCast_div_add_atTop (1:ℝ)).comp (tendsto_add_atTop_nat 1)).mul_const
    (phase.real S/log 2)
  simp only [Function.comp_def,Nat.cast_add,Nat.cast_one,one_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun m => (after_bounds m hs).1) (fun m => (after_bounds m hs).2)

theorem after_univ (m : ℕ) : 0 < γ.real (after m univ) := by
  have h := (after_bounds m MeasurableSet.univ).1
  rw [probReal_univ] at h
  have := log_two_pos
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) (by positivity)

theorem conditional (hs : MeasurableSet S) :
    Tendsto (fun m => γ.real (after m S) / γ.real (after m univ)) atTop (𝓝 (phase.real S)) := by
  have := log_two_pos
  have ht := (after_limit hs).div (after_limit MeasurableSet.univ)
    (by rw [probReal_univ]; positivity)
  rw [probReal_univ,div_div_div_cancel_right₀ log_two_pos.ne',div_one] at ht
  exact ht.congr fun m => mul_div_mul_left _ _ (by positivity)

end
end Tidal.Balance
