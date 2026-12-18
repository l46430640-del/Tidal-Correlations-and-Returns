import Tidal.Spelling.Match
import Tidal.Budget.Series

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Spelling (tally shared tally_next)
open Subsequence (letter)

/-- Before the bit split the same bill covers both orbits. A zero
costs a bounded amount, since only digits one and two can emit it. -/
def bill (B : ℝ) (u : ℕ → Bool) (n : ℕ) :=
  ∑ i ∈ Finset.range n, if u i then B else min B (log 96)

variable {x y B : ℝ} {a w L k : ℕ}

theorem fee_low (hB : 0 < B) (hx : Point x) :
    fee B x ≤ if bit x then B else min B (log 96) := by
  split
  · exact (fee_range hB x).2
  rename_i ho
  by_cases ht : digit x 0 ≤ 2
  · rcases ht.eq_or_lt with hh|hh
    · rw [fee,if_pos hh]
      exact le_min hB.le (log_nonneg (by norm_num))
    exact le_min (fee_range hB x).2 (by
      simpa only [Nat.cast_ofNat,show (48:ℝ)*2 = 96 by norm_num] using fee_bounded B hh)
  have hh : (3:ℝ) ≤ 1/x :=
    le_trans (show (3:ℝ) ≤ digit x 0 by exact_mod_cast (show 3 ≤ digit x 0 by omega))
      (Nat.floor_le (one_div_pos.mpr hx.1.1).le)
  have he : bit x = true := decide_eq_true
    (show x < median by linarith [(le_div_iff₀ hx.1.1).mp hh,Streak.center.1])
  exact False.elim (ho he)

theorem bill_le (B : ℝ) (u : ℕ → Bool) (n : ℕ) : bill B u n ≤ B*n := by
  have hh (i : ℕ) : (if u i then B else min B (log 96)) ≤ B := by
    split
    · exact le_rfl
    exact min_le_left ..
  refine (Finset.sum_le_sum (s := Finset.range n) fun i _ => hh i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

theorem bill_tally (B : ℝ) (u : ℕ → Bool) (n : ℕ) :
    bill B u n ≤ B*tally u n+log 96*n := by
  induction n with
  | zero => simp [bill,tally]
  | succ n ih =>
    rw [bill,Finset.sum_range_succ,tally_next]
    unfold bill at ih
    split <;> push_cast <;> linarith only [ih,log_pos (by norm_num : (1:ℝ) < 96),
      min_le_right B (log 96)]

theorem common_bill_to {g : ℕ} (hg : g ≤ gap x y) (z : ℝ) (hz : z ∈ ({x,y} : Set ℝ)) (a : ℕ) (B : ℝ) :
    bill B (letter (gaussMap^[a] z)) (g-a) =
      bill B (fun i => letter x (a+i)) (g-a) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Subsequence.letter_tail]
  rcases (show z = x ∨ z = y by simpa using hz) with rfl|rfl
  · rfl
  have he : letter x (a+i) = letter z (a+i) := by
    by_contra hd
    have := Nat.sInf_le (s := {j | differs x z j}) (m := a+i) hd
    have hj := Finset.mem_range.mp hi
    change gap x z ≤ a+i at this
    omega
  rw [← he]

theorem common_bill (z : ℝ) (hz : z ∈ ({x,y} : Set ℝ)) (a : ℕ) (B : ℝ) :
    bill B (letter (gaussMap^[a] z)) (gap x y-a) =
      bill B (fun i => letter x (a+i)) (gap x y-a) :=
  common_bill_to le_rfl z hz a B

theorem count_bill {j : ℕ} (hB : 0 < B)
    (ha : a ≤ min (gap x y) (Echo.splitAt x y))
    (hw : min (gap x y) (Echo.splitAt x y) ≤ a+w)
    (hl : gap x y ≤ Echo.splitAt x y+L)
    (hk : Spelling.ongoing x y (Echo.splitAt x y+j) < k) :
    bill B (fun i => letter x (a+i)) (gap x y-a) ≤ B*((w:ℝ)+k+j-1) + log 96*L := by
  let g := gap x y
  let n := Echo.splitAt x y
  change min g n ≤ a+w at hw
  change a ≤ min g n at ha
  change g ≤ n+L at hl
  have hp := log_nonneg (show (1:ℝ) ≤ 96 by norm_num)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  rcases le_or_gt g (n+j) with hg|hg
  · have ht := (bill_le B (fun i => letter x (a+i)) (g-a)).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (show g-a ≤ w+j by omega)) hB.le)
    push_cast at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hk' hB.le,
      mul_nonneg hp (Nat.cast_nonneg (α := ℝ) L)]
  let u (i) := letter x (a+i)
  let v (i) := letter x (n+j+i)
  have hh : bill B u (g-a) = bill B u (n+j-a) + bill B v (g-(n+j)) := by
    unfold bill
    rw [show g-a = n+j-a+(g-(n+j)) by omega,Finset.sum_range_add]
    simp only [u,v,← Nat.add_assoc,show a+(n+j-a) = n+j by omega]
  change bill B u (g-a) ≤ _
  rw [hh]
  have h₁ := (bill_le B u (n+j-a)).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show n+j-a ≤ w+j by omega)) hB.le)
  have h₂ := bill_tally B v (g-(n+j))
  have h₃ : (tally v (g-(n+j)):ℝ)+1 ≤ k := by
    exact_mod_cast (show tally v (g-(n+j))+1 ≤ k from hk)
  have h₄ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show g-(n+j) ≤ L by omega))
    (log_nonneg (show (1:ℝ) ≤ 96 by norm_num))
  push_cast at h₁ ⊢
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hB.le,h₄]

theorem shared_bill (hB : 0 < B)
    (ha : a ≤ min (gap x y) (Echo.splitAt x y))
    (hw : min (gap x y) (Echo.splitAt x y) ≤ a+w)
    (hl : gap x y ≤ Echo.splitAt x y+L)
    (hb : log 96*L ≤ B) (hk : shared x y < k) :
    bill B (fun i => letter x (a+i)) (gap x y-a) ≤ B*((w+k+3:ℕ):ℝ) := by
  have ht := count_bill (j := 3) hB ha hw hl hk
  push_cast at ht ⊢
  linarith only [ht,hb]

end
end Tidal.Budget
