import Tidal.Trim.Preceding

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Trim
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real Deviation Watch Crossover
open scoped Classical
variable {x : ℝ} {j k : ℕ} {n : ℝ → ℕ} {F : ℝ → ℝ}

def amount (D : ℕ → ℕ) (k : ℕ) := ∑ i ∈ Finset.range k, D i

def biggest (D : ℕ → ℕ) (k : ℕ) := (Finset.range k).sup D

/-- The two partial eras are included, without using any future digit. -/
def longest (D : ℕ → ℕ) (start P k : ℕ) :=
  max start (max (biggest D k) (P-(start+amount D k)))

theorem amount_succ (D : ℕ → ℕ) (k : ℕ) : amount D (k+1) = amount D k+D k :=
  Finset.sum_range_succ ..

theorem amount_eq (x : ℝ) (k : ℕ) : (amount (digit x) k : ℝ) = raw x k := by
  simp [amount,raw]

theorem biggest_eq (x : ℝ) (k : ℕ) : biggest (digit x) k = peak x k := by
  induction k with
  | zero => simp [biggest,peak]
  | succ k ih =>
    unfold biggest at *
    rw [Finset.range_add_one,Finset.sup_insert,ih,peak,sup_comm]

theorem longest_le {D : ℕ → ℕ} {b P z : ℕ} :
    longest D b P k ≤ z ↔
      b ≤ z ∧ (∀ i < k, D i ≤ z) ∧ P-(b+amount D k) ≤ z := by
  simp [longest,biggest,Finset.sup_le_iff]

theorem visible {b P : ℕ}
    (hh : b+amount (digit x) k ≤ P) (hu : P ≤ b+amount (digit x) (k+1)) :
    let M := longest (digit x) b P k
    M ≤ P ∧ rest x k ≤ (P:ℝ)-M ∧ (P:ℝ)-M ≤ rest x (k+1)+b := by
  let a := P-(b+amount (digit x) k)
  have hz : a ≤ digit x k := by rw [amount_succ] at hu; unfold a; omega
  have he : (P:ℝ) = b+raw x k+a := by
    rw [← amount_eq]
    exact_mod_cast (show P = b+amount (digit x) k+a by unfold a; omega)
  obtain ⟨hl,hr⟩ := between_rest x k (a := a) ⟨Nat.cast_nonneg _,by exact_mod_cast hz⟩
  have hs : (P:ℝ)-longest (digit x) b P k ∈ Icc (rest x k) (rest x (k+1)+b) := by
    rw [longest,biggest_eq,Nat.cast_max,Nat.cast_max]
    change (P:ℝ)-max (b:ℝ) (max (peak x k:ℝ) (a:ℝ)) ∈ _
    unfold partialRest at hl hr
    have hp : (P:ℝ)-max (peak x k:ℝ) (a:ℝ) = b+(raw x k + a - max (peak x k:ℝ) (a:ℝ)) := by
      rw [he]; ring
    refine ⟨le_sub_iff_add_le.mpr ?_,?_⟩
    · rw [add_max]
      refine max_le ?_ (by linarith only [hp,hl,Nat.cast_nonneg (α := ℝ) b])
      unfold rest
      linarith only [he,Nat.cast_nonneg (α := ℝ) (peak x k),Nat.cast_nonneg (α := ℝ) a]
    exact (sub_le_sub (le_refl _) (le_max_right ..)).trans (by linarith only [hp,hr])
  refine ⟨?_,hs⟩
  exact_mod_cast sub_nonneg.mp ((rest_nonneg _ _).trans hs.1)

end
end Tidal.Trim
