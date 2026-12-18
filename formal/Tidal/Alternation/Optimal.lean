import Tidal.Alternation.Prefer
import Tidal.Alternation.Average
import Tidal.Spelling.Tally

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation Subsequence
open Deviation (mbit bit median)
open Fresh (spell)
open scoped Classical

open Spelling (alternating tally)

def stroke : ℕ → Set ℝ
  | 0 => univ
  | k+1 => spell alternating (2*k+1)

def front (b : Bool) (k : ℕ) :=
  if b then stroke (k+1) else prepend false (stroke k)

variable {A B D : Set ℝ}

theorem Below.trans (h : Below A B) (g : Below B D) : Below A D :=
  fun _ ht => (h _ ht).trans (g _ ht)

theorem Below.mono (h : A ⊆ B) : Below A B := by
  intro t ht
  exact setIntegral_mono_set (test ht).integrable.integrableOn
    (ae_restrict_of_ae (ae_gaussMeasure_mem_unit.mono fun _ hx =>
      ((test ht).unit (Ioo_subset_Icc_self hx)).1)) h.eventuallyLE

theorem stroke_eq (k : ℕ) : stroke k = spell alternating (2*k-1) := by
  cases k with
  | zero => simp [stroke,spell]
  | succ k => rw [stroke,show 2*(k+1)-1=2*k+1 by omega]

theorem stroke_meas (k : ℕ) : MeasurableSet (stroke k) := by
  cases k
  · exact MeasurableSet.univ
  exact Fresh.measurable_spell _ _

theorem first (b : Bool) (k : ℕ) :
    MeasurableSet (front b k) ∧ ∀ x ∈ front b k, bit x = b := by
  cases b
  · exact ⟨measurable false (stroke_meas _),fun _ h => h.1⟩
  exact ⟨stroke_meas (k+1),fun _ h => h 0 (by omega)⟩

theorem recurrence (k : ℕ) :
    stroke (k+2) = prepend true (prepend false (stroke (k+1))) := by
  rw [stroke,stroke,Nat.mul_succ,Nat.add_assoc,show 2+1=1+1+1 by decide,← Nat.add_assoc,
    ← Nat.add_assoc,Fresh.cons,Fresh.cons]
  have h : (fun i => alternating (i+1+1)) = alternating := by
    funext i
    simp [alternating,show i+1+1=i+2 by omega]
  rw [h]
  rfl

private theorem improve (a b : Bool) (k : ℕ) :
    Below (prepend a (front b k)) (front a ((if b then 1 else 0)+k)) := by
  cases a <;> cases b <;> simp only [front,Bool.false_eq_true,if_false,if_true,
    zero_add,Nat.one_add]
  · exact skip (stroke_meas _)
  · exact Below.mono Subset.rfl
  · cases k
    · apply Below.mono
      rw [stroke,stroke,show 2*0+1=0+1 by decide,Fresh.cons]
      exact fun _ h => ⟨h.1,by simp [spell]⟩
    rw [recurrence]
    exact Below.mono Subset.rfl
  rw [recurrence,stroke,Fresh.cons]
  exact fun t ht => prefer ht _ _

theorem best (u : ℕ → Bool) (n : ℕ) :
    Below (spell u (n+1)) (front (u 0) (tally (fun i => u (i+1)) n)) := by
  induction n generalizing u with
  | zero =>
    rw [Fresh.cons]
    have he : spell (fun i => u (i+1)) 0 = univ := by simp [spell]
    rw [he]
    cases h : u 0
    · exact Below.mono Subset.rfl
    simp only [front,if_true,tally,Finset.range_zero,Finset.sum_empty,stroke,zero_add,
      mul_zero,Fresh.cons]
    exact Below.mono (fun _ h => ⟨h.1,by simp [spell]⟩)
  | succ n ih =>
    let v (i : ℕ) := u (i+1)
    let k := tally (fun i => v (i+1)) n
    have he : tally v (n+1) = (if v 0 then 1 else 0)+k := by
      simp only [k,tally,Finset.sum_range_succ',add_comm]
    have hf := first (v 0) k
    rw [Fresh.cons,show tally (fun i => u (i+1)) (n+1) = _ from he]
    refine ((ih v).extend (u 0) (Fresh.measurable_spell v _) hf.1
      (fun _ h => h 0 (by omega)) hf.2).trans (improve _ _ _)

theorem optimal (u : ℕ → Bool) (n : ℕ) :
    γ.real (spell u n) ≤ γ.real (stroke (tally u n)) := by
  cases n with
  | zero => exact measureReal_mono (subset_univ _)
  | succ n =>
    let k := tally (fun i => u (i+1)) n
    have he : tally u (n+1) = (if u 0 then 1 else 0)+k := by
      simp only [k,tally,Finset.sum_range_succ',add_comm]
    refine (best u n).gauss.trans ?_
    rw [he]
    cases u 0
    · simp only [front,Bool.false_eq_true,if_false,zero_add]
      have h : prepend false (stroke k) ⊆ gaussMap ⁻¹' stroke k := fun _ h => h.2
      refine (measureReal_mono h).trans_eq ?_
      rw [measureReal_def,measurePreserving_gaussMap.measure_preimage
        (stroke_meas _).nullMeasurableSet]
      rfl
    rw [if_pos rfl,Nat.one_add]
    exact le_rfl

end
end Tidal.Alternation
