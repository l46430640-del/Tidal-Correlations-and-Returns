import Tidal.Bell.Rings

open Set Filter Topology Real MeasureTheory
namespace Tidal.Guess
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Spelling
open Subsequence (letter)
open Echo (splitAt)
open Budget (joint)
open Alert (Found Rounded split terminal confirmed resolved found_iff exact_report matching)

variable {A C d B η x y M Z r s : ℝ} {a w J : ℕ}

/-- Stop at the first bit not certified at both sites. -/
def missing (M r s : ℝ) :=
  sInf {i | ¬(terminal r (4*exp (-M)) i ∧ terminal s (4*exp (-M)) i)}

theorem missing_finite (M r s : ℝ) : missing M r s ≤ 2*⌈M⌉₊+1 :=
  Nat.sInf_le (show 2*⌈M⌉₊+1 ∈ {i |
    ¬(terminal r (4*exp (-M)) i ∧ terminal s (4*exp (-M)) i)} from
    fun h => by have := h.1.finite; omega)

/-- Accept a certificate first. A prediction is allowed only at a
certified length split, and only on the requested round. -/
def answer (a w : ℕ) (M r s : ℝ) :=
  match Alert.report a M r s with
  | some p => if a+w = min p.1 p.2 then some p else none
  | none => if Found Prod.snd r s (4*exp (-M)) w then some (a+missing M r s,a+w) else none

def rule (w J : ℕ) (price : ℕ → ℝ) : Bell.Detector := fun a r s =>
  if J ≤ a then answer a w (Bell.scale a (price a)) r s else none

theorem quiet (h : Bell.Reliable A C d B η J) {price : ℕ → ℝ}
    (hb : split Prod.fst x y (gap x y)) (hd : split Prod.snd x y (splitAt x y))
    (ha : a+w < joint x y) (hr : Rounded A C d B η x (price a) a r)
    (hs : Rounded A C d B η y (price a) a s) :
    rule w J price a r s = none := by
  unfold rule
  split
  next hi =>
    have hp := h a hi _ _ _ hr
    have hq := h a hi _ _ _ hs
    have hl := (Nat.le_add_right a w).trans ha.le
    unfold answer
    cases hv : Alert.report a (Bell.scale a (price a)) r s with
    | some p =>
      rw [exact_report hv hp hq (matching hb hd hl)]
      exact if_neg ha.ne
    | none =>
      have ht : a+w < splitAt x y := ha.trans_le (min_le_right ..)
      exact if_neg fun h' => ht.ne ((found_iff hd (by omega) hp hq).mp h').2.2
  rfl

theorem certain_dates (he : a+w = joint x y)
    (h : Alert.report a M r s = some (gap x y,splitAt x y)) :
    answer a w M r s = some (gap x y,splitAt x y) := by
  unfold answer
  rw [h]
  exact if_pos he

theorem next_date (ha : a+w = splitAt x y) (hn : splitAt x y < gap x y-1)
    (hb : split Prod.fst x y (gap x y)) (hd : split Prod.snd x y (splitAt x y))
    (hp : |r-gaussMap^[a] x| ≤ 4*exp (-M)) (hq : |s-gaussMap^[a] y| ≤ 4*exp (-M))
    (ht : terminal r (4*exp (-M)) (gap x y-1-a))
    (hu : terminal s (4*exp (-M)) (gap x y-1-a)) :
    answer a w M r s = some (gap x y,splitAt x y) := by
  have he : a+w = joint x y := ha.trans (min_eq_right (by omega)).symm
  have hl := (Nat.le_add_right a w).trans_eq he
  have hf := (found_iff hd (show a ≤ splitAt x y by omega) hp hq).mpr
    ⟨ht.before (show w < gap x y-1-a by omega),hu.before (by omega),ha⟩
  by_cases hc : confirmed M r s
  · exact certain_dates he (Alert.answer hc hp hq (matching hb hd hl))
  have h₀ : missing M r s = gap x y-a := by
    unfold missing
    apply first_eq
    refine ⟨fun h => hc ⟨_,_,resolved.prove h.1 h.2 hp hq (hb.shift (by omega)),hf⟩,?_⟩
    intro i hi
    obtain he|he := lt_or_eq_of_le (show i ≤ gap x y-1-a by omega)
    · exact not_not.mpr ⟨(ht.before he).terminal,(hu.before he).terminal⟩
    subst i
    exact not_not.mpr ⟨ht,hu⟩
  simp only [answer,Alert.report,if_neg hc,if_pos hf,h₀,Nat.add_sub_of_le (show a ≤ gap x y by omega),ha]

end
end Tidal.Guess
