import Tidal.Guess.Cell
import Tidal.Spelling.Headroom

open Set Filter Topology Real MeasureTheory
namespace Tidal.Guess
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Spelling
open Subsequence (letter)
open Echo (splitAt)

variable {x y z : ℝ} {p m i : ℕ} {b : Bool}

private theorem unit_cut (hx : 0 < x) (hy : 0 < y)
    (hi : (i:ℝ) < 1/x) (hi' : 1/x < i+1) (hj : (i:ℝ) < 1/y) (hj' : 1/y < i+1)
    (hm : 2 ≤ m) : (y ≤ 1/(m:ℝ) → x ≤ 1/(m:ℝ)) ∧ (1/(m:ℝ) ≤ y → 1/(m:ℝ) ≤ x) := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rcases le_or_gt m i with h|h
  · have he : (m:ℝ) ≤ i := by exact_mod_cast h
    exact ⟨fun _ => by simpa using one_div_le_one_div_of_le hp (he.trans hi.le),
      fun h' => False.elim (by linarith [one_div_le_one_div_of_le (one_div_pos.mpr hp) h'])⟩
  have he : (i:ℝ)+1 ≤ m := by exact_mod_cast h
  exact ⟨fun h' => False.elim (by linarith [one_div_le_one_div_of_le hy h']),
    fun _ => by simpa using one_div_le_one_div_of_le (one_div_pos.mpr hx) (hi'.le.trans he)⟩

private theorem reciprocal_cut (hx : Point x) (h : digit x 0 = 1) :
    (↑(digit x 1+1):ℝ) < 1/(1-x) ∧ 1/(1-x) < (↑(digit x 1+1):ℝ)+1 := by
  have he : 1/x = 1+gaussMap x := by simpa [h] using hx.reciprocal 0
  have hp : 0 < gaussMap x := (hx.iter 1).1.1
  have hq : 1/(1-x) = 1+1/gaussMap x := by
    conv_lhs => rw [← one_div_one_div x,he]
    rw [show 1-1/(1+gaussMap x) = gaussMap x/(1+gaussMap x) by field_simp; ring]
    field_simp
    ring
  have hd : 1/gaussMap x = digit x 1+gaussMap^[2] x := hx.reciprocal 1
  push_cast
  constructor <;> linarith [hd,(hx.iter 2).1.1,(hx.iter 2).1.2]

/-- Every comparison used for the tail estimate is settled before
the second one. After a zero the cuts have the form 1-1/m. -/
theorem same_side (hy : Point y) (hz : z ∈ cell y p) (hp : 1 ≤ p)
    (hb : b = false → 2 ≤ p) (m : ℕ) (hm : 2 ≤ m) :
    (y ≤ cut b m → z ≤ cut b m) ∧ (cut b m ≤ y → cut b m ≤ z) := by
  have hx := hz.1
  have hs (j : ℕ) (hj : j < p) := Streak.matching hy hx (same_word.mpr (hx.eq_word hz.2.1).symm) hj
  have hd := hs 0 hp
  have ha : 1/z = digit y 0 + gaussMap^[1] z := by rw [hd]; exact hx.reciprocal 0
  have ht : 1/y = digit y 0 + gaussMap^[1] y := hy.reciprocal 0
  have hu (j : ℕ) (hj : 2 ≤ j) :=
    unit_cut (i := digit y 0) hx.1.1 hy.1.1 (by linarith [(hx.iter 1).1.1])
      (by linarith [(hx.iter 1).1.2]) (by linarith [(hy.iter 1).1.1])
      (by linarith [(hy.iter 1).1.2]) hj
  cases b
  · simp only [cut,Bool.false_eq_true,if_false]
    by_cases hd' : digit y 0 = 1
    · have he := reciprocal_cut hy hd'
      rw [hs 1 (hb rfl)] at he
      have hf := reciprocal_cut hx (hd.symm.trans hd')
      have hh := unit_cut (sub_pos.mpr hx.1.2) (sub_pos.mpr hy.1.2) hf.1 hf.2 he.1 he.2 hm
      exact ⟨fun h => by linarith [hh.2 (by linarith)],fun h => by linarith [hh.1 (by linarith)]⟩
    have he : 1 ≤ digit y 0 := by rw [← hy.nat_digit]; exact (digits y 0).pos
    have hv : (2:ℝ) ≤ digit y 0 := by exact_mod_cast (show 2 ≤ digit y 0 by omega)
    have hw := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ m by exact_mod_cast hm)
    have hv' : y < 1/2 := by
      simpa only [one_div_one_div] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 2)
        (show 2 < 1/y by linarith [(hy.iter 1).1.1])
    have hhalf := (hu 2 le_rfl).1 (by norm_num; exact hv'.le)
    push_cast at hhalf
    constructor <;> intro <;> linarith
  exact hu m hm

end
end Tidal.Guess
