import Tidal.Deadline.Both

open Set Filter Topology Real MeasureTheory
namespace Tidal.Deadline
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Budget (bill joint)
open Echo (splitAt)
open Subsequence (letter)

variable {x y z B : ℝ} {a w k n L : ℕ}

theorem last_one (x : ℝ) {n g : ℕ} (h : n < g) :
    ∃ p, n ≤ p ∧ p < g ∧ (p = n ∨ letter x p = true) ∧
      ∀ i, p < i → i < g → letter x i = false := by
  let P (i) := i < g ∧ (i = n ∨ letter x i = true)
  have hn : P n := ⟨h,.inl rfl⟩
  let p := Nat.findGreatest P g
  obtain ⟨hh,he⟩ := Nat.findGreatest_spec (P := P) h.le hn
  refine ⟨p,Nat.le_findGreatest h.le hn,hh,he,?_⟩
  intro i hi hg
  exact Bool.eq_false_iff.mpr fun h => (Nat.findGreatest_is_greatest hi hg.le) ⟨hg,.inr h⟩

theorem bill_add (hB : 0 < B) {u : ℕ → Bool} (h : n < k) (he : u n = true) :
    bill B u n + B ≤ bill B u k := by
  have hm : Monotone (bill B u) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [bill,bill,Finset.sum_range_succ]
    apply le_add_of_nonneg_right
    split
    · exact hB.le
    exact le_min hB.le (log_nonneg (by norm_num))
  refine le_trans ?_ (hm (Nat.succ_le_of_lt h))
  rw [bill,bill,Finset.sum_range_succ,he,if_pos rfl]

def overhead := log (48*10^9)

theorem overhead_nonneg : 0 ≤ overhead := log_nonneg (by norm_num)

def extraFee (L : ℕ) : ℝ := log 96*L + overhead + surcharge L

theorem extraFee_pos (L : ℕ) : 0 ≤ extraFee L :=
  add_nonneg (add_nonneg (mul_nonneg (log_nonneg (by norm_num))
    (Nat.cast_nonneg _)) overhead_nonneg) (surcharge_nonneg L)

theorem letters_eq (hz : z ∈ ({x,y} : Set ℝ)) (hi : n < gap x y) :
    letter z n = letter x n := by
  rcases (show z = x ∨ z = y by simpa using hz) with rfl|rfl
  · rfl
  by_contra he
  exact hi.not_ge (Nat.sInf_le (show n ∈ {i | differs x z i} from Ne.symm he))

private theorem split_bill {g : ℕ} (he : g ≤ gap x y) (hB : 0 < B) (hx : Point z) (hz : z ∈ ({x,y} : Set ℝ))
    (ha : a+w = splitAt x y) (hn : splitAt x y < n) (hg : n < g)
    (hb : letter x n = true) :
    spend B (gaussMap^[a] z) (n-a) + B ≤
      w*B + Budget.fee B (gaussMap^[splitAt x y] z) +
        bill B (fun i => letter x (splitAt x y+1+i)) (g-(splitAt x y+1)) := by
  let m := splitAt x y+1
  have hq : letter (gaussMap^[m] z) (n-m) = true := by
    rw [← Subsequence.letter_tail,Nat.add_sub_of_le (show m ≤ n from hn),letters_eq hz (hg.trans_le he),hb]
  have ht := bill_add hB (show n-m < g-m by unfold m; omega) hq
  have hv := Budget.pay_until hB (hx.iter m) (le_refl (n-m))
    (fun _ hi => (not_lt_of_ge hi.1 hi.2).elim)
  rw [Budget.common_bill_to he z hz] at ht
  have he : spend B (gaussMap^[a] z) (n-a) =
      spend B (gaussMap^[a] z) w + Budget.fee B (gaussMap^[splitAt x y] z) +
        spend B (gaussMap^[m] z) (n-m) := by
    unfold spend
    rw [show n-a = w+1+(n-m) by unfold m; omega,Finset.sum_range_add,Finset.sum_range_succ,
      ← Function.iterate_add_apply,add_comm w a,ha]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
      show w+1+i+a = i+m by unfold m; omega]
  rw [he,add_assoc _ (spend ..) B]
  exact add_le_add (add_le_add_left (flat B _ w hB) _)
    ((add_le_add_left hv B).trans ht)

/-- Only ones strictly before the final matched one can cost a full
charge. A bounded pair at the split costs a fixed amount instead. -/
def Allowed (x y : ℝ) (g k : ℕ) (D : ℝ) :=
  let q := Spelling.tally (fun i => letter x (splitAt x y+1+i)) (g-(splitAt x y+1))
  q ≤ k ∨ q ≤ k+1 ∧ ∀ z ∈ ({x,y} : Set ℝ), (digit z (splitAt x y):ℝ)+1 ≤ 10^9*exp D

theorem allowed_of_due {g : ℕ} {D : ℝ} (hd : 0 ≤ D) (hk : Spelling.dueOnes x y g < k+1) :
    Allowed x y g k D := by
  unfold Spelling.dueOnes at hk
  dsimp only [Allowed]
  split at hk
  · rename_i h
    refine .inr ⟨by omega,fun z hz => ?_⟩
    have he : digit z (splitAt x y) < 1000000000 := by
      rcases (show z = x ∨ z = y by simpa using hz) with rfl|rfl
      · exact h.1
      exact h.2
    have hu : (digit z (splitAt x y):ℝ)+1 ≤ 1000000000 := by exact_mod_cast he
    linarith only [hu,one_le_exp_iff.mpr hd]
  exact .inl (by omega)

private theorem permitted {D : ℝ} {t : ℝ} (hd : 0 ≤ D)
    (ht : (digit t 0:ℝ)+1 ≤ 10^9*exp D) : Budget.fee B t ≤ overhead + D := by
  have he : 0 < 48*Watch.d t := by linarith [Watch.d_pos t]
  unfold Budget.fee
  split
  · exact add_nonneg overhead_nonneg hd
  apply (min_le_right ..).trans
  rw [log_le_iff_le_exp he,exp_add,overhead,exp_log (by norm_num)]
  unfold Watch.d
  linarith only [ht]

theorem pay_with {g : ℕ} {D : ℝ} (hd : 0 ≤ D) (he : g ≤ gap x y) (hz : z ∈ ({x,y} : Set ℝ)) (hB : 0 < B) (hx : Point z)
    (ha : a+w = splitAt x y) (hl : g ≤ splitAt x y + L)
    (hk : Allowed x y g k D) (hn : splitAt x y ≤ n) (hg : n < g)
    (hb : n = splitAt x y ∨ letter x n = true) :
    spend B (gaussMap^[a] z) (n-a) + surcharge L ≤
      (↑(w+k):ℝ)*B + extraFee L + D := by
  have ht := mul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 96)) (Nat.cast_nonneg (α := ℝ) L)
  rw [add_right_comm _ (extraFee L) D,extraFee,← add_assoc]
  apply add_le_add_left
  rcases hn.eq_or_lt with he|hn
  · rw [← he,← ha,Nat.add_sub_cancel_left]
    push_cast
    linarith only [ht,hd,overhead_nonneg,flat B (gaussMap^[a] z) w hB,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hB.le]
  have hs := split_bill he hB hx hz ha hn hg (hb.resolve_left hn.ne')
  let q := Spelling.tally (fun i => letter x (splitAt x y+1+i)) (g-(splitAt x y+1))
  have hh : bill B (fun i => letter x (splitAt x y+1+i)) (g-(splitAt x y+1)) ≤
      B*q + log 96*L := (Budget.bill_tally ..).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (log_nonneg (by norm_num))) _)
  push_cast
  change q ≤ k ∨ _ at hk
  rcases hk with hk|⟨hk,hh'⟩
  · linarith only [hs,hh,(Budget.fee_range hB (gaussMap^[splitAt x y] z)).2,hd,
      overhead_nonneg,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hB.le]
  have hq : (q:ℝ) ≤ k+1 := by exact_mod_cast hk
  have hfee : Budget.fee B (gaussMap^[splitAt x y] z) ≤ overhead+D :=
    permitted hd (hh' _ hz)
  linarith only [hs,hh,hfee,mul_le_mul_of_nonneg_left hq hB.le]

theorem pay_to {g : ℕ} (he : g ≤ gap x y) (hz : z ∈ ({x,y} : Set ℝ)) (hB : 0 < B) (hx : Point z)
    (ha : a+w = splitAt x y) (hl : g ≤ splitAt x y + L)
    (hk : Spelling.dueOnes x y g < k+1) (hn : splitAt x y ≤ n) (hg : n < g)
    (hb : n = splitAt x y ∨ letter x n = true) :
    spend B (gaussMap^[a] z) (n-a) + surcharge L ≤
      (↑(w+k):ℝ)*B + extraFee L := by
  simpa using pay_with le_rfl he hz hB hx ha hl (allowed_of_due le_rfl hk) hn hg hb

end
end Tidal.Deadline
