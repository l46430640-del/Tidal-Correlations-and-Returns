import Tidal.Polarity.Cell
import Tidal.Timing.Events

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}
open Shadow Timing
variable {a : Train} {J : ℕ → ℕ} {C t u v : ℝ} {m : ℕ}

def mark (b c : Bool) (r : ℕ → ℝ) (u : ℝ) (i : ℕ) : ℝ :=
  if side b i = c ∧ r i < u then 1 else 0

def count (b c : Bool) (r : ℕ → ℝ) (u : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, mark b c r u i

theorem reversed (b : Bool) (i k : ℕ) : side (side b (i+k)) k = side b i := by
  rw [side_add]
  unfold side
  split_ifs <;> simp

theorem entry (h : Chain a x J C) (b : Bool) (m : ℕ) :
    step^[m] (side b 3,x) = (side b (J m+1),gaussMap^[m] x) := by
  rw [iteration,← side_add,h.code_sum,offset]
  congr 2
  omega

theorem offset_test (h : Chain a x J C) (b c : Bool) (m k : ℕ) (t : ℝ) :
    test c k t (step^[m] (side b 3,x)) =
      if k ≤ J (m+1)-J m ∧ gaussMap^[m+1] x < t ∧ side (side b (J (m+1)+1)) k = c
      then 1 else 0 := by
  have he : step (step^[m] (side b 3,x)) = (side b (J (m+1)+1),gaussMap^[m+1] x) := by
    rw [← Function.iterate_succ_apply' step,entry h]
  rw [entry h] at he
  have hd : digit (gaussMap^[m] x) 0 = J (m+1)-J m := (h.lengths m).symm
  have hg : gaussMap (gaussMap^[m] x) = gaussMap^[m+1] x := (Function.iterate_succ_apply' ..).symm
  simp only [test,indicator,cell,mem_ofPred_eq,Ranks.tails,he,entry h,hd,hg,and_assoc]

theorem increment (h : Chain a x J C) (b c : Bool) (k : ℕ)
    (ht : t ∈ Ioc (0:ℝ) 1) (hi : J m < i) (hj : i ≤ J (m+1)) :
    mark b c (q a.r) (k+t) i - mark b c (q a.r) k i =
      if i+k = J (m+1)+1 then test c k t (step^[m] (side b 3,x)) else 0 := by
  have hh := h.raw_position hi hj
  have hv := (h.point.iter (m+1)).1
  rw [offset_test h]
  unfold mark
  by_cases he : i+k = J (m+1)+1
  · have hc : J (m+1)-i+1 = k := by omega
    have hz : q a.r i = k+gaussMap^[m+1] x := by
      rw [← hc,hh,Nat.cast_add,Nat.cast_one,add_comm (↑(J (m+1)-i):ℝ)]
    rw [if_pos he,hz,show side (side b (J (m+1)+1)) k = side b i by rw [← he,reversed]]
    have hd : k ≤ J (m+1)-J m := by omega
    have hl : ¬ (k:ℝ)+gaussMap^[m+1] x < k := not_lt.mpr (le_add_of_nonneg_right hv.1.le)
    simp only [hl,hd,false_and,if_false,sub_zero,true_and,add_lt_add_iff_left,and_comm]
  rw [if_neg he]
  have he' : (q a.r i < k+t) ↔ (q a.r i < k) := by
    rcases lt_or_gt_of_ne he with hl|hl
    · have ha : (k:ℝ) ≤ ↑(J (m+1)-i) := by exact_mod_cast (show k ≤ J (m+1)-i by omega)
      exact iff_of_false (by linarith [hv.1,ht.2]) (by linarith [hv.1])
    have ha : (↑(J (m+1)-i):ℝ)+2 ≤ k := by exact_mod_cast (show J (m+1)-i+2 ≤ k by omega)
    exact iff_of_true (by linarith [hv.2,ht.1]) (by linarith [hv.2])
  simp [he']

end
end Tidal.Polarity
