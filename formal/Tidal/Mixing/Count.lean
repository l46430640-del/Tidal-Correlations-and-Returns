import Tidal.Mixing.Product

open Set Filter Topology Real
namespace Tidal.Mixing
noncomputable section
open BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! Linear variance for an arbitrary sequence of targets. -/

open Deviation
abbrev Targets := ℕ → Set Pair

def event (A : Targets) (n : ℕ) := moves n n ⁻¹' A n
def mark (A : Targets) (n : ℕ) : Pair → ℝ := (event A n).indicator 1
def hits (A : Targets) (n : ℕ) (p : Pair) := ∑ i ∈ Finset.range n, mark A i p
def mean (A : Targets) (n : ℕ) := ∑ i ∈ Finset.range n, invariant.real (A i)

variable {A : Targets} {i n : ℕ}

theorem mark_bounds (A : Targets) (n : ℕ) (p : Pair) : mark A n p ∈ I := by
  by_cases h : p ∈ event A n <;> simp [mark,h,I]

theorem hits_mono (A : Targets) (p : Pair) : Monotone fun n => hits A n p :=
  monotone_nat_of_le_succ fun n => by
    simp only [hits,Finset.sum_range_succ]; exact le_add_of_nonneg_right (mark_bounds ..).1

theorem mean_mono (A : Targets) : Monotone (mean A) :=
  monotone_nat_of_le_succ fun n => by
    simp only [mean,Finset.sum_range_succ]; exact le_add_of_nonneg_right measureReal_nonneg

theorem convolution (n : ℕ) : (∑ i ∈ Finset.range n, decay (n-i)) ≤ 16 := by
  have hs : HasSum decay 16 := by
    convert! hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num) using 1
    norm_num
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), decay (n-i) := by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (decay_pos _).le
    _ = ∑ i ∈ Finset.range (n+1), decay i := Finset.sum_range_reflect decay (n+1)
    _ ≤ _ := (hs.summable.sum_le_tsum _ (fun i _ => (decay_pos i).le)).trans_eq hs.tsum_eq

abbrev Good (A : Targets) := ∀ i, Connected (A i)
namespace Good

variable (h : Good A)
include h

theorem measured (n : ℕ) : MeasurableSet (event A n) :=
  (measurable_moves n n) (h n).meas

theorem int_mark (n : ℕ) : Integrable (mark A n) invariant :=
  (integrable_const _).indicator (h.measured n)

theorem int_hits (n : ℕ) : Integrable (hits A n) invariant :=
  integrable_finsetSum _ fun i _ => h.int_mark i

theorem rate (n : ℕ) : ∫ p, mark A n p ∂invariant = invariant.real (A n) := by
  rw [mark,integral_indicator_one (h.measured n)]
  exact (Recurrence.preserve n).measureReal_preimage (h n).meas.nullMeasurableSet

theorem average (n : ℕ) : ∫ p, hits A n p ∂invariant = mean A n := by
  unfold hits mean
  rw [integral_finsetSum _ (fun i _ => h.int_mark i)]
  simp_rw [h.rate]

theorem int_mul {f : Pair → ℝ} (hf : Integrable f invariant) (n : ℕ) :
    Integrable (fun p => f p*mark A n p) invariant :=
  hf.mul_bdd (h.int_mark n).aestronglyMeasurable (c := 1)
    (.of_forall fun p => (Real.norm_of_nonneg (mark_bounds A n p).1).trans_le (mark_bounds A n p).2)

theorem joint (hi : i ≤ n) :
    ∫ p, mark A i p*mark A n p ∂invariant ≤
      (invariant.real (A i)+10*decay (n-i))*invariant.real (A n) := by
  have he : (fun p => mark A i p*mark A n p) =
      (event A i ∩ event A n).indicator 1 := by
    funext p
    by_cases ha : p ∈ event A i <;> by_cases hb : p ∈ event A n <;> simp [mark,ha,hb]
  have eq : event A i ∩ event A n =
      moves i i ⁻¹' (A i ∩ moves (n-i) (n-i) ⁻¹' A n) := by
    ext p
    simp only [event,mem_inter_iff,mem_preimage,moves_add,Nat.sub_add_cancel hi]
  rw [he,integral_indicator_one ((h.measured i).inter (h.measured n)),eq,
    (Recurrence.preserve i).measureReal_preimage
      ((h i).meas.inter ((measurable_moves _ _) (h n).meas)).nullMeasurableSet]
  exact product (h i) (h n).meas _

theorem pairs (n : ℕ) :
    ∫ p, hits A n p*mark A n p ∂invariant ≤
      (mean A n + 160)*invariant.real (A n) := by
  simp only [hits,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => h.int_mul (h.int_mark i) n)]
  refine (Finset.sum_le_sum (fun i hi => h.joint (Finset.mem_range.mp hi).le)).trans ?_
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  exact add_le_add le_rfl (by linarith only [convolution n])

end Good

end
end Tidal.Mixing
