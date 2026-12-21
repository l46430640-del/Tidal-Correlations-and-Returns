import Tidal.Tube.Count
import Tidal.Tube.Constant
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! The tolerance itself gives the normalization for every shrinking
sequence whose sum diverges, even if infinitely many terms are zero. -/

open Asymptotics Letter

theorem lower_bound : ∃ k > 0, ∀ t ∈ I, k*t ≤ probability t := by
  have hc := half_pos coefficient_pos
  obtain ⟨a,ha,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (volume_limit.eventually (lt_mem_nhds (half_lt_self coefficient_pos)))
  let b := min a 1
  have hb : 0 < b := lt_min ha zero_lt_one
  have hh (t : ℝ) (ht : 0 < t) (he : t ≤ b) : coefficient/2*t ≤ probability t :=
    ((lt_div_iff₀ ht).mp (hs (show t ∈ Ioc (0:ℝ) a from ⟨ht,he.trans (min_le_left ..)⟩))).le
  refine ⟨coefficient/2*b,mul_pos hc hb,?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · simp [← h,probability_zero]
  rcases le_total t b with he|he
  · calc
      _ ≤ coefficient/2*t := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hc.le (min_le_right ..)) h.le
      _ ≤ _ := hh _ h he
  exact (mul_le_of_le_one_right (mul_pos hc hb).le ht.2).trans
    ((hh b hb le_rfl).trans (probability_mono he))

def budget (w : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, w i

variable {w : ℕ → ℝ}

theorem budget_grows (hw : 0 ≤ w) (hd : ¬Summable w) : Tendsto (budget w) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg hw).mp hd

theorem expected_grows (hw : ∀ i, w i ∈ I) (hd : ¬Summable w) :
    Tendsto (expected w) atTop atTop := by
  obtain ⟨k,hk,h⟩ := lower_bound
  apply tendsto_atTop_mono _ ((budget_grows (fun i => (hw i).1) hd).const_mul_atTop hk)
  intro n
  rw [budget,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h _ (hw i)

theorem small_error (hw : 0 ≤ w) (h : Tendsto w atTop (𝓝 0)) :
    (fun i => probability (w i) - coefficient*w i) =o[atTop] w := by
  apply isLittleO_iff.mpr
  intro ε hε
  have ht := eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp volume_limit) ε hε)
  filter_upwards [h.eventually ht] with i hi
  rcases (hw i).eq_or_lt with e|e
  · change 0 = w i at e
    simp [← e,probability_zero]
  have he := hi e
  rw [Real.dist_eq,div_sub' e.ne',abs_div,abs_of_pos e,div_lt_iff₀ e] at he
  rw [Real.norm_eq_abs,Real.norm_of_nonneg e.le,mul_comm coefficient]
  exact he.le

theorem expected_limit (hw : 0 ≤ w) (h : Tendsto w atTop (𝓝 0)) (hd : ¬Summable w) :
    Tendsto (fun n => expected w n / budget w n) atTop (𝓝 coefficient) := by
  have ht := budget_grows hw hd
  have hs := ((small_error hw h).sum_range hw ht).tendsto_div_nhds_zero.add_const coefficient
  rw [zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,expected,budget]
  unfold budget at hn
  field_simp
  ring

theorem Reliable.shrinking {A C A' C' x y : ℝ}
    (r : Reliable w (x,y)) (hw : ∀ i, w i ∈ I) (b : Logbook A C x) (c : Logbook A' C' y)
    (h : Tendsto w atTop (𝓝 0)) (hd : ¬Summable w) :
    Tendsto (fun n => (count b c w n:ℝ)/budget w n) atTop (𝓝 coefficient) := by
  have ht := expected_grows hw hd
  have hm := (r.rate hw b c ht).mul (expected_limit (fun i => (hw i).1) h hd)
  rw [one_mul] at hm
  refine hm.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_div_cancel₀ hn.ne'

end
end Tidal.Tube
