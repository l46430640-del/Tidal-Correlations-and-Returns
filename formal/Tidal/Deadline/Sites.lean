import Tidal.Deadline.Marks

open Set Filter Topology Real MeasureTheory
namespace Tidal.Deadline
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Resolution (danger)

/-- Before the next one, only the inverse branches 1 and 2 are possible.
A level adds at most twice as many cuts and uses a quarter of the scale. -/
def sites : ℕ → Finset ℝ
  | 0 => {median,1/3,1/2}
  | n+1 => (sites n).image (gaussInv 1) ∪ (sites n).image (gaussInv 2)

def shrink (n : ℕ) (r : ℝ) := (1/4:ℝ)^n*r

def layer (n : ℕ) (r : ℝ) :=
  ⋃ t ∈ sites n, extra t (shrink n r)

def guards (r : ℝ) := danger r (r^2) ∪ ⋃ n, layer n r

variable {r x t : ℝ} {i n : ℕ}

theorem site_pos (h : t ∈ sites n) : 0 < t := by
  induction n generalizing t with
  | zero =>
    simp only [sites,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact Fluctuation.mark.1
    · norm_num
    norm_num
  | succ n ih =>
    simp only [sites,Finset.mem_union,Finset.mem_image] at h
    rcases h with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ <;>
      exact gaussInv_pos (by norm_num) (ih ha).le

theorem site_count (n : ℕ) : (sites n).card ≤ 3*2^n := by
  induction n with
  | zero =>
    simp only [sites,pow_zero,mul_one]
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans
      (by simp)))
  | succ n ih =>
    rw [sites,pow_succ]
    exact (Finset.card_union_le ..).trans ((Nat.add_le_add
      (Finset.card_image_le.trans ih) (Finset.card_image_le.trans ih)).trans_eq (by ring))

theorem shrink_pos (n : ℕ) (hr : 0 < r) : 0 < shrink n r := by
  unfold shrink
  positivity

theorem shrink_le (h : i ≤ n) (hr : 0 < r) : shrink n r ≤ shrink i r :=
  mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) hr.le

theorem shrink_bound (n : ℕ) (hr : 0 < r) : shrink n r ≤ r := by
  simpa [shrink] using shrink_le (Nat.zero_le n) hr

theorem guards_meas (r : ℝ) : MeasurableSet (guards r) :=
  (Resolution.danger_meas ..).union (MeasurableSet.iUnion fun _ =>
    MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ =>
      MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => measurableSet_Icc)

theorem original (h : x ∉ guards r) : x ∉ cuts r := by
  have he (t : ℝ) (ht : t ∈ sites 0) : x ∉ extra t r := by
    intro hx
    apply h
    refine .inr (mem_iUnion.mpr ⟨0,mem_iUnion₂.mpr ⟨t,ht,?_⟩⟩)
    simpa only [shrink,pow_zero,one_mul] using hx
  simp only [cuts,mem_union,not_or]
  exact ⟨⟨⟨fun hx => h (.inl hx),he _ (by simp [sites])⟩,he _ (by simp [sites])⟩,
    he _ (by simp [sites])⟩

private theorem budget (n : ℕ) (hr : 0 < r) (hs : r ≤ 1) :
    volume (layer n r) ≤ ENNReal.ofReal (12*r*(1/2:ℝ)^n) := by
  have hp := shrink_pos n hr
  have hh (t) := cost t hp ((shrink_bound n hr).trans hs)
  refine (measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum fun t _ => hh t).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (show ((sites n).card:ℝ) ≤ 3*2^n by
    exact_mod_cast site_count n) (by positivity)).trans_eq ?_
  unfold shrink
  rw [show (1/2:ℝ) = 2*(1/4) by norm_num,mul_pow]
  ring

theorem guards_width (hr : 0 < r) (hs : r ≤ 1) :
    phase (guards r) ≤ ENNReal.ofReal (32*r) := by
  have h : volume (danger r (r^2)) ≤ ENNReal.ofReal (8*r) := by
    simpa only [one_mul,mul_one,show (1:ℝ)+7 = 8 by norm_num] using
      Resolution.width (by norm_num : (0:ℝ) ≤ 1) hr hs
  refine (Measure.restrict_le_self (μ := volume) (s := Ioo 0 1) _).trans
    ((measure_union_le _ _).trans ((add_le_add h ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun n => budget n hr hs))).trans_eq ?_))
  have hs := (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).mul_left (12*r)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs,tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end
end Tidal.Deadline
