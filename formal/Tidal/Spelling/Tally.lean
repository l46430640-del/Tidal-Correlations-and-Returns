import Tidal.Fresh.Letters

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation
open Fresh (spell)
open scoped ENNReal Classical

def tally (u : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, if u i then 1 else 0

variable {u v : ℕ → Bool} {j k n : ℕ}

theorem tally_next (u : ℕ → Bool) (n : ℕ) :
    tally u (n+1) = tally u n + if u n then 1 else 0 :=
  Finset.sum_range_succ _ _

theorem tally_add (u : ℕ → Bool) (n k : ℕ) :
    tally u (n+k) = tally u n + tally (fun i => u (n+i)) k :=
  Finset.sum_range_add _ _ _

theorem tally_le (u : ℕ → Bool) (n : ℕ) : tally u n ≤ n := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally_next]; split <;> omega

theorem tally_true (n : ℕ) : tally (fun _ => true) n = n := by simp [tally]

theorem tally_eq (h : ∀ i < n, u i = v i) : tally u n = tally v n :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

def stop (u : ℕ → Bool) (k : ℕ) := sInf {i | k ≤ tally u i}

theorem stopped (h : k ≤ tally u n) :
    stop u k ≤ n ∧ tally u (stop u k) = k ∧ (stop u k = 0 ∨ u (stop u k-1) = true) := by
  have hf : Set.Nonempty {i | k ≤ tally u i} := ⟨n,h⟩
  have ht : k ≤ tally u (stop u k) := Nat.sInf_mem hf
  have hm (i) (hi : k ≤ tally u i) : stop u k ≤ i := Nat.sInf_le hi
  refine ⟨hm _ h,?_⟩
  cases he : stop u k with
  | zero =>
    rw [he] at ht
    simp [tally] at ht ⊢
    exact ht.symm
  | succ i =>
    have hl : tally u i < k := lt_of_not_ge fun ha => by have := hm _ ha; omega
    rw [he,tally_next] at ht
    rw [tally_next,Nat.add_sub_cancel]
    split at ht
    · rename_i hi
      simp [hi]
      omega
    omega

theorem spell_eq (h : ∀ i < n, u i = v i) : spell u n = spell v n := by
  ext x
  exact forall_congr' fun i => imp_congr_ctx Iff.rfl fun h' => by rw [h i h']

theorem spell_add (u : ℕ → Bool) (n k : ℕ) :
    spell u (n+k) = spell u n ∩ gaussMap^[n] ⁻¹' spell (fun i => u (n+i)) k := by
  ext x
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega),fun i hi => by
      rw [← Subsequence.letter_tail]
      exact h _ (by omega)⟩
  rintro ⟨ha,hb⟩ i hi
  rcases lt_or_ge i n with hn|hn
  · exact ha i hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Subsequence.letter_tail]
  exact hb j (by omega)

def alternating (i : ℕ) := decide (i % 2 = 0)

theorem alternating_tally (k : ℕ) : tally alternating (2*k) = k := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [Nat.mul_succ,tally_next,tally_next,ih]
    simp [alternating]

theorem odd_tally (k : ℕ) : tally alternating (2*k-1) = k := by
  cases k with
  | zero => simp [tally]
  | succ k =>
    rw [show 2*(k+1)-1=2*k+1 by omega,tally_next,alternating_tally]
    simp [alternating]

end
end Tidal.Spelling
