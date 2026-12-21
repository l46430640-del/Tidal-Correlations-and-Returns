import Tidal.Balance.LongEra

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Entropy (Point digit point_ae)

/-- The observed word starts with two consecutive ones. Its next
bit after the first 2j symbols is zero. -/
def signature : ℕ → Bool
  | 0 => true
  | i+1 => alternating i

variable {x : ℝ} {j : ℕ}

theorem double_one (hx : Point x) (hv : bit (gaussMap x) = true) :
    bit x = true ↔ x ∈ Ioo (0:ℝ) (1/3) := by
  have h' : gaussMap x < median := of_decide_eq_true hv
  have hh := Ranks.ones_iff hx
  simp only [Ranks.ones,Ranks.tails,mem_ofPred_eq,h',and_true,Ranks.digit_iff hx
    (by decide : 0 < 3),Nat.cast_ofNat] at hh
  simp only [bit,decide_eq_true_eq,mem_Ioo,hx.1.1,true_and,hh]

theorem zones (hj : 0 < j) (b : Bool) :
    (spell signature (2*j+if b then 1 else 0) : Set ℝ) =ᵐ[phase]
      Warning.zone alternating (2*j-1) b := by
  filter_upwards [point_ae] with x hx
  apply propext
  let s := 2*j-1
  have he : 2*j = s+1 := by unfold s; omega
  have h₁ : 0 < s := by unfold s; omega
  have h₀ : alternating 0 = true := by decide
  have h₂ : alternating s = false := by
    rw [Spelling.alternating,decide_eq_false_iff_not]
    omega
  have ht (i : ℕ) : letter x (i+1) = letter (gaussMap x) i := by
    rw [letter,letter,Function.iterate_succ_apply]
  change x ∈ spell signature (2*j+if b then 1 else 0) ↔
    x ∈ Ioo _ _ ∧ gaussMap x ∈ spell alternating s ∧ (b = true → letter x (s+1) = false)
  rw [he]
  constructor
  · intro h
    have hp : bit (gaussMap x) = true := by
      change letter (gaussMap x) 0 = true
      rw [← ht,h 1 (by omega)]
      exact h₀
    refine ⟨(double_one hx hp).mp (h 0 (by omega)),fun i hi => ?_,?_⟩
    · rw [← ht,h _ (by omega),signature]
    intro hb
    rw [h _ (by rw [if_pos hb]; omega),signature,h₂]
  rintro ⟨hu,hv,hw⟩ (_|i) hi
  · exact (double_one hx ((hv 0 h₁).trans h₀)).mpr hu
  rw [signature]
  by_cases h : i < s
  · rw [ht,hv i h]
  cases b
  · simp at hi; omega
  have heq : i = s := by simp at hi; omega
  rw [heq,h₂,hw rfl]

theorem signature_price (hj : 0 < j) :
    Warning.error j = phase.real (spell signature (2*j)) +
      phase.real (spell signature (2*j+1)) := by
  unfold Warning.error Warning.area
  rw [measureReal_congr (zones hj false).symm,measureReal_congr (zones hj true).symm]
  rfl

/-- Giving up a single era more than halves the sharp risk. -/
theorem double_gain (hj : 0 < j) : 2*Warning.error (j+1) < Warning.error j := by
  linarith only [(price_range hj).1,(price_range (Nat.succ_pos j)).2,peak_step j,
    Spelling.peak_pos j]

end
end Tidal.Balance
