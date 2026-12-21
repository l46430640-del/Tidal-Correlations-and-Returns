import Tidal.Deadline.Payment
import Tidal.Alert.Terminal

open Set Filter Topology Real MeasureTheory
namespace Tidal.Deadline
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Echo (splitAt)
open Spelling (dueOnes)
open Subsequence (letter)

variable {A C d B η x y z ε M r : ℝ} {a w k L : ℕ}

theorem Clear.through_with {g : ℕ} (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (heq : g ≤ gap x y) (ha : a+w = splitAt x y) (hn : splitAt x y < g)
    (hl : g ≤ splitAt x y+L) (hk : Allowed x y g k (bonus a))
    (hz : z ∈ ({x,y} : Set ℝ)) (hd : |r-gaussMap^[a] z| ≤ 8*exp (-M)) :
    r ∈ Ioo (0:ℝ) 1 ∧ Alert.through r (gaussMap^[a] z) (g-a) := by
  have hi : a ≤ splitAt x y := (Nat.le_add_right ..).trans_eq ha
  have he := h.start (n := splitAt x y) (min_le_right ..)
  rw [← ha,Nat.add_sub_cancel] at he
  have next (t : ℝ) (b c : ℕ) : digit t (b+c) = digit (gaussMap^[b] t) c := by
    rw [digit,digit,add_comm b,Function.iterate_add_apply]
  have hb := h.price a he
  have hp := (flat (rate a) (gaussMap^[a] z) w hb).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right w k)) hb.le).trans
      (le_add_of_nonneg_right (extraFee_pos L)))
  have hh := (h.read a he hi _ hz w hp r hd).1
  refine ⟨hh.1,fun i ht => ?_⟩
  by_cases hj : i ≤ w
  · exact ⟨(hh.2 i hj).1,fun _ => (hh.2 i hj).2⟩
  obtain ⟨p,hp,hg,h₁,h₂⟩ := last_one x hn
  have hz' : Point z := by
    rcases (show z = x ∨ z = y by simpa using hz) with rfl|rfl
    · exact h.points.1
    exact h.points.2
  obtain ⟨hu,_,htail⟩ := h.spare a he hi _ hz (p-a) L (pay_with (bonus_nonneg a) heq hz hb hz' ha hl hk hp hg h₁) r hd
  rcases le_or_gt i (p-a) with ht'|ht'
  · exact ⟨(hu.2 i ht').1,fun _ => (hu.2 i ht').2⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show p-a+1 ≤ i by omega)
  have hb (t : ℕ) (h' : a+(p-a+1)+t < g) :
      letter (gaussMap^[a+(p-a+1)] z) t = false := by
    rw [← Subsequence.letter_tail,letters_eq hz (h'.trans_le heq)]
    exact h₂ _ (by omega) h'
  have he' := htail j (by omega) (fun t h' => hb t (by omega))
  change letter r _ = letter (gaussMap^[a] z) _ ∧ _
  rw [Subsequence.letter_tail r,← Subsequence.letter_tail z,← add_assoc a,Subsequence.letter_tail z (a+_)]
  refine ⟨he'.1,fun hg' => ?_⟩
  rw [next r,← next z,← add_assoc a,next z (a+_)]
  exact he'.2 (hb j (by omega))

theorem Clear.through {g : ℕ} (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (heq : g ≤ gap x y) (ha : a+w = splitAt x y) (hn : splitAt x y < g)
    (hl : g ≤ splitAt x y+L) (hk : dueOnes x y g < k+1)
    (hz : z ∈ ({x,y} : Set ℝ)) (hd : |r-gaussMap^[a] z| ≤ 8*exp (-M)) :
    r ∈ Ioo (0:ℝ) 1 ∧ Alert.through r (gaussMap^[a] z) (g-a) := by
  exact h.through_with heq ha hn hl (allowed_of_due (bonus_nonneg a) hk) hz hd

end
end Tidal.Deadline
