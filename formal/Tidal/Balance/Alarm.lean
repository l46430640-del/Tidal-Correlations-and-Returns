import Tidal.Balance.Readings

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
open Crossover (gap)
open Echo (splitAt)
open Budget (joint)
open Deadline (Clear extraFee)
open Alert (Found Rounded)
open Spelling (Neighbor)

variable {A C d B η x y ε M ρ : ℝ} {w k L J : ℕ} {price : ℕ → ℝ}

/-- Both dates are announced on the prescribed round. The fallback
requires a certified first digit disagreement. -/
def answer (j a w : ℕ) (M r s : ℝ) :=
  match Alert.report a M r s with
  | some p => if a+w = min p.1 p.2 then some p else none
  | none =>
    if Found Prod.snd r s (4*exp (-M)) w then
      let light := mode (threshold w (a+w)) (digit r w) (digit s w)
      some (a+w+1+predict j a light (gaussMap^[w+1] s),a+w)
    else none

def rule (j w J : ℕ) (price : ℕ → ℝ) : Bell.Detector := fun a r s =>
  if J ≤ a then answer j a w (Bell.scale a (price a)) r s else none

/-- Only the cost, lead, round and current two numbers enter the
detector. All auxiliary tolerances occur solely in this proof. -/
theorem rings (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (hl : gap x y ≤ splitAt x y+L)
    (hsafe : Neighbor x y → ¬exposed (k+1) (threshold w) x y ∧
      ∀ u, |gaussMap^[splitAt x y+1] y-u| ≤ ρ → Stable L (gaussMap^[splitAt x y+1] y) u)
    (hj : Bell.Reliable A C d B η J) (hi : max J L ≤ joint x y-w)
    (hz : M ≤ Bell.scale (joint x y-w) (price (joint x y-w)))
    (hm : 4*exp (-Bell.scale (joint x y-w) (price (joint x y-w))) ≤ ρ*exp (-M)) :
    Bell.Rings A C d B η x y w (rule (k+1) w J price) price := by
  refine ⟨h.space,?_⟩
  intro a ha r s hr hs
  have hstart := h.start (n := joint x y) le_rfl
  obtain ⟨_,v⟩ := h.window (joint x y-w) hstart
    ((Nat.sub_le ..).trans (min_le_right ..))
  have hu := Alert.matching v.bits v.digits ((Nat.le_add_right a w).trans ha)
  rw [rule]
  by_cases he : a+w = joint x y
  · rw [← he,Nat.add_sub_cancel] at hi hz hm
    obtain ⟨hJ,hL⟩ := max_le_iff.mp hi
    have hp := hj a hJ x _ _ hr
    have hq := hj a hJ y _ _ hs
    rw [if_pos hJ,if_pos he,answer]
    cases hc : Alert.report a (Bell.scale a (price a)) r s with
    | some p =>
      rw [Alert.exact_report hc hp hq hu]
      exact if_pos he
    | none =>
      have hneed : ¬Deadline.Allowed x y (gap x y) k (Deadline.bonus a) := by
        intro hk
        have hh : M ≤ price a := hz.trans (min_le_left ..)
        have h₁ : Rounded A C d B η x M a r := by
          obtain ⟨p,hp,ht⟩ := hr
          exact ⟨p,hp,ht.trans (exp_le_exp.mpr (neg_le_neg hh))⟩
        have h₂ : Rounded A C d B η y M a s := by
          obtain ⟨q,hq,ht⟩ := hs
          exact ⟨q,hq,ht.trans (exp_le_exp.mpr (neg_le_neg hh))⟩
        rw [Bell.sharpen (h.report_with he hl hk h₁ h₂) hz] at hc
        cases hc
      obtain ⟨hn,hg,hk⟩ := need_forecast he hneed
      have hne : x ≠ y := fun e => v.digits.1 (by rw [e])
      have hw : Neighbor x y := ⟨h.points.2,hne,fun _ ht =>
        Deadline.letters_eq (y := y) (by simp) (by omega)⟩
      obtain ⟨hd,ht⟩ := hsafe hw
      obtain ⟨hf,hr',hs',hb⟩ := read_pair h hn v.digits hz hm hp hq
      have ht' := exact_date v.bits h.points.2 (Nat.succ_pos k) hL hl hk (ht _ hb) hd
      simp only [if_pos hf,hr',hs',hn,ht']
  rw [if_neg he]
  split
  next hi =>
    have hp := hj a hi _ _ _ hr
    have hq := hj a hi _ _ _ hs
    unfold answer
    cases hc : Alert.report a (Bell.scale a (price a)) r s with
    | some p =>
      rw [Alert.exact_report hc hp hq hu]
      exact if_neg he
    | none =>
      have ht : a+w < splitAt x y := (lt_of_le_of_ne ha he).trans_le (min_le_right ..)
      exact if_neg fun h' => ht.ne ((Alert.found_iff v.digits (by omega) hp hq).mp h').2.2
  rfl

end
end Tidal.Balance
