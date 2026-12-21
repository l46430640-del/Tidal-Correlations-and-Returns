import Tidal.Balance.Stable
import Tidal.Deadline.Final

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Entropy (Point digit)
open Crossover (gap)
open Echo (splitAt)
open Spelling (stop stopped tally_eq)

variable {x y t u : ℝ} {n j i k a L : ℕ} {light : Bool} {v : ℕ → Bool}

/-- Offset from the next return. The search is bounded by the
round number and uses the measured phase at the second site. -/
def predict (j a : ℕ) (light : Bool) (t : ℝ) :=
  if h : ∃ i ≤ a, letter t i = true ∧ tally (letter t) (i+1) = quotaOnes j light then
    Nat.find h+1 + if vote light (letter t) (Nat.find h) t then 1 else 0
  else 0

theorem predict_eq (h : Stable L t u) (ha : L ≤ a) (hi : i ≤ L)
    (ht : t ∈ spell v (i+1)) (hv : v i = true)
    (he : tally v (i+1) = quotaOnes j light) :
    predict j a light u = i+1 + if vote light v i t then 1 else 0 := by
  have hm (l) (hl : l < i+1) : letter u l = v l :=
    (congrArg Prod.fst (h l (by omega) light)).trans (ht l hl)
  have hl := (hm i (by omega)).trans hv
  have hk := (tally_eq hm).trans he
  have hb : vote light (letter u) i u = vote light v i t := by
    refine (congrArg Prod.snd (h i hi light)).trans ?_
    change vote light (letter t) i t = _
    rw [vote,vote,choice_eq (n := i) (u := v) (v := letter t) ht]
  unfold predict
  split
  next hh =>
    have hc := Nat.find_spec hh
    rw [last_unique hc.2.1 hl (hc.2.2.trans hk.symm),hb]
  next hh => exact (hh ⟨i,hi.trans ha,hl,hk⟩).elim

theorem last (hj : 0 < j) (hq : quotaOnes j light ≤ tally v n) :
    ∃ i, i+1 ≤ n ∧ v i = true ∧ tally v (i+1) = quotaOnes j light := by
  obtain ⟨h₁,h₂,h₃⟩ := stopped hq
  cases he : stop v (quotaOnes j light) with
  | zero =>
    rw [he] at h₂
    simp [tally,quotaOnes] at h₂
    split at h₂ <;> omega
  | succ i =>
    rw [he] at h₁ h₂ h₃
    exact ⟨i,h₁,h₃.resolve_left (Nat.succ_ne_zero _),h₂⟩

theorem exact_date (hb : Alert.split Prod.fst x y (gap x y))
    (hy : Point y) (hj : 0 < j) (ha : L ≤ a) (hg : gap x y ≤ n+L)
    (hq : quotaOnes j light ≤ tally (stream x n) (gap x y-(n+1)))
    (h : Stable L (gaussMap^[n+1] y) u)
    (hd : gaussMap^[n+1] y ∉ danger j light (stream x n)) :
    n+1+predict j a light u = gap x y := by
  obtain ⟨i,hi,hv,he⟩ := last hj hq
  have ht : gaussMap^[n+1] y ∈ spell (stream x n) (i+1) := by
    intro l hl
    rw [← Subsequence.letter_tail,stream]
    exact Deadline.letters_eq (y := y) (by simp) (by omega)
  have hc := correct (q := choice light (stream x n) i (gaussMap^[n+1] y))
    (x := gaussMap^[i+1] (gaussMap^[n+1] y)) (a := stream x n (i+1))
    (b := stream x n (i+2))
    (fun hr => hd ⟨i,hv,he,included (hy.iter _) hv ht hr⟩)
  rw [predict_eq h ha (by omega : i ≤ L) ht hv he]
  have hdif (m : ℕ) (hm : letter (gaussMap^[n+1] y) m ≠ stream x n m) :
      gap x y ≤ n+1+m := by
    exact le_of_not_gt fun hl => hm (by
      rw [← Subsequence.letter_tail]
      exact Deadline.letters_eq (y := y) (by simp) hl)
  rcases hc with ⟨h₀,h₁⟩|⟨h₀,h₁,h₂⟩
  · simp only [vote,decide_eq_true_eq,if_neg h₀,Nat.add_zero]
    exact le_antisymm (by omega) (hdif (i+1) h₁)
  have h₂' : letter (gaussMap^[n+1] y) (i+2) ≠ stream x n (i+2) := by
    rw [letter,Function.iterate_succ_apply']
    exact h₂
  have hu := hdif (i+2) h₂'
  have hl : gap x y ≠ n+1+(i+1) := by
    intro heq
    have hh : letter x (gap x y) ≠ letter y (gap x y) := hb.1
    rw [heq,Subsequence.letter_tail y] at hh
    exact hh h₁.symm
  simp only [vote,decide_eq_true_eq,if_pos h₀]
  omega

/-- Extra precision makes the exceptional range of small digits
grow to infinity, with no change in the log-log coefficient. -/
def threshold (w n : ℕ) := exp (Deadline.bonus (n-w))

theorem threshold_top (w : ℕ) : Tendsto (threshold w) atTop atTop := by
  refine tendsto_exp_atTop.comp (Deadline.bonus_top.comp ?_)
  exact tendsto_atTop.2 fun k => (eventually_ge_atTop (k+w)).mono (fun n hn => by
    change k ≤ n-w
    omega)

theorem need_forecast {w : ℕ} (ha : a+w = Budget.joint x y)
    (h : ¬Deadline.Allowed x y (gap x y) k (Deadline.bonus a)) :
    a+w = splitAt x y ∧ splitAt x y+1 < gap x y ∧
      quotaOnes (k+1) (mode (threshold w (splitAt x y)) (digit x (splitAt x y))
        (digit y (splitAt x y))) ≤ tally (stream x (splitAt x y)) (gap x y-(splitAt x y+1)) := by
  have ht : ¬tally (stream x (splitAt x y)) (gap x y-(splitAt x y+1)) ≤ k :=
    fun h₀ => h (.inl h₀)
  have hl : splitAt x y+1 < gap x y := by
    by_contra! hh
    rw [Nat.sub_eq_zero_of_le hh] at ht
    simp [tally] at ht
  have he := ha.trans (min_eq_right (show splitAt x y ≤ gap x y by omega))
  refine ⟨he,hl,?_⟩
  unfold quotaOnes
  split
  next hm =>
    by_contra! hh
    refine h (.inr ⟨Nat.le_of_lt_succ hh,?_⟩)
    rw [mode,decide_eq_true_eq,threshold,← he,Nat.add_sub_cancel] at hm
    have hb := one_le_exp (Deadline.bonus_nonneg a)
    intro z hz
    rw [← he]
    rcases (show z = x ∨ z = y by simpa using hz) with rfl|rfl
    · linarith only [hm.1,hb]
    have h' : (digit z (a+w):ℝ) < 10000 := by exact_mod_cast hm.2
    linarith only [h',hb]
  exact Nat.lt_of_not_ge ht

end
end Tidal.Balance
