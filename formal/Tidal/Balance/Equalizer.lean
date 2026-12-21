import Tidal.Balance.Shares
import Tidal.Balance.Quantile

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

variable {v u : ℕ → Bool} {f : ℝ → ℝ} {n s : ℕ} {x : ℝ}

/-- Excess of the ordinary prediction over the minimax value on a
continuation starting with zero. -/
def excess (f : ℝ → ℝ) (v : ℕ → Bool) (s : ℕ) :=
  load f (post v s (color false)) - value f v s

def cut (f : ℝ → ℝ) (v : ℕ → Bool) (s : ℕ) (b : Bool) :=
  quota f (post v s (pair b)) s (excess f v s)

def part (q : Bool → ℝ) (b : Bool) := pair b ∩ Iio (q b)

def delay (q : Bool → ℝ) := part q false ∪ part q true

/-- First two bits of the unseen continuation are a and b.
The permitted error sets include later coincidences. -/
def risk (q : Bool → ℝ) (a b : Bool) :=
  if a then color true ∪ delay q else color false \ part q (!b)

def loss (f : ℝ → ℝ) (v : ℕ → Bool) (s : ℕ) (a b : Bool) :=
  post v s (risk (cut f v s) a b)

theorem cut_eq (f : ℝ → ℝ) (he : ∀ i < s, v i = u i) : cut f v s = cut f u s := by
  unfold cut excess value post
  rw [Spelling.spell_eq he]

theorem part_meas (q : Bool → ℝ) (b : Bool) :
    MeasurableSet (part q b) := (pair_meas b).inter measurableSet_Iio

theorem delay_meas (q : Bool → ℝ) : MeasurableSet (delay q) :=
  (part_meas q _).union (part_meas q _)

theorem risk_meas (q : Bool → ℝ) (a b : Bool) : MeasurableSet (risk q a b) := by
  unfold risk
  split
  · exact (color_meas _).union (delay_meas q)
  exact (color_meas _).diff (part_meas q _)

theorem loss_meas (f : ℝ → ℝ) (v : ℕ → Bool) (s : ℕ) (a b : Bool) :
    MeasurableSet (loss f v s a b) := post_meas _ _ (risk_meas ..)

theorem cut_load (hf : Past f) (hv : v n = true) (b : Bool) :
    load f (post v (n+1) (part (cut f v (n+1)) b)) = excess f v (n+1) := by
  have hh := shares hf hv
  have hi : excess f v (n+1) ∈ Icc 0 (load f (post v (n+1) (pair b))) := by
    unfold excess value
    constructor <;> linarith only [hh.1.1,hh.1.2,hh.2 b,hf.nonneg (spell v (n+1))]
  rw [← quota_eq hf.toLaw (n+1) hi]
  congr 1
  simp only [post,part,cut,preimage_inter,inter_assoc]

theorem Law.split {A B : Set ℝ} (hf : Law f) (v : ℕ → Bool) (s : ℕ)
    (hb : MeasurableSet B) (hd : Disjoint A B) :
    load f (post v s (A ∪ B)) = load f (post v s A) + load f (post v s B) := by
  rw [← hf.union (post_meas v s hb) (disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp hd hx.2 hy.2)]
  simp only [post,preimage_union,inter_union_distrib_left]

theorem paid (q : Bool → ℝ) (h : x ∈ delay q) : bit x = false := by
  rcases h with h|h <;> exact h.1.1

/-- The deterministic choices on 00 and 01 give exactly the same
integrated risk for all three continuations, including at a critical tolerance. -/
theorem equalize (hf : Past f) (hv : v n = true) (a b : Bool) :
    load f (loss f v (n+1) a b) = value f v (n+1) := by
  let q := cut f v (n+1)
  have ht (d) : load f (post v (n+1) (part q d)) = excess f v (n+1) := cut_load hf hv d
  cases a
  · have hh : (color false \ part q (!b)) ∪ part q (!b) = color false :=
      sdiff_union_of_subset (fun _ h => h.1.1)
    have he := hf.toLaw.split v (n+1) (part_meas q (!b))
      (disjoint_sdiff_left (t := color false) (s := part q (!b)))
    rw [hh,ht,excess] at he
    exact (show load f (post v (n+1) (color false \ part q (!b))) = _ by linarith only [he])
  change load f (post v (n+1) (color true ∪ delay q)) = _
  have hd : Disjoint (color true) (delay q) :=
    disjoint_left.mpr fun _ hx hy => Bool.false_ne_true ((paid q hy).symm.trans hx)
  have hi : Disjoint (part q false) (part q true) := disjoint_left.mpr
    fun _ hx hy => Bool.false_ne_true (hx.1.2.symm.trans hy.1.2)
  rw [hf.toLaw.split _ _ (delay_meas _) hd,delay,hf.toLaw.split _ _ (part_meas ..) hi,ht,ht]
  unfold excess value
  linarith only [two hf.toLaw v (n+1)]

/-- Outside the enlarged loss set the guessed first disagreement is exact. -/
theorem correct {q : Bool → ℝ} {a b : Bool} (hx : x ∉ risk q a b) :
    (x ∉ delay q ∧ bit x ≠ a) ∨
    (x ∈ delay q ∧ bit x = a ∧ bit (gaussMap x) ≠ b) := by
  cases a
  · by_cases he : bit x = false
    · have hi : x ∈ part q (!b) := Classical.byContradiction fun h => hx ⟨he,h⟩
      have ht : bit (gaussMap x) = !b := hi.1.2
      exact .inr ⟨by cases b; exact .inr hi; exact .inl hi,he,by simp [ht]⟩
    exact .inl ⟨fun h => he (paid q h),he⟩
  exact .inl ⟨fun h => hx (.inr h),fun h => hx (.inl h)⟩

end
end Tidal.Balance
