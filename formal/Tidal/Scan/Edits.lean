import Tidal.Deviation.Matching

open Set Filter Topology Real
namespace Tidal.Letter.Scan
noncomputable section
open Deviation
open scoped Classical

/-! Finite tests on the two observed bit strings. Both readers may
inspect the entire pair before deciding which indices to retain. -/

variable (u v : ℕ → Bool)

def errors (n : ℕ) (s t : Finset ℕ) :=
  ∑ i ∈ Finset.range s.card,
    if u (indices n s i) ≠ v (indices n t i) then (1:ℝ) else 0

def attainable (n d : ℕ) : Set ℝ :=
  {z | ∃ s ⊆ Finset.range n, ∃ t ⊆ Finset.range n,
    s.card = t.card ∧ n-s.card ≤ d ∧ z = errors u v n s t / s.card}

def best (n d : ℕ) := sInf (attainable u v n d)

def reconciled (n d : ℕ) :=
  ∃ s ⊆ Finset.range n, ∃ t ⊆ Finset.range n, s.card = t.card ∧ n-s.card ≤ d ∧
    ∀ i < s.card, u (indices n s i) = v (indices n t i)

def removals (n : ℕ) := sInf {d | reconciled u v n d}

def removalRate (n : ℕ) := (removals u v n:ℝ)/n

theorem minimum_deletions (n d : ℕ) :
    reconciled u v n d ↔ removals u v n ≤ d := by
  have hn : {i | reconciled u v n i}.Nonempty :=
    ⟨n,∅,Finset.empty_subset _,∅,Finset.empty_subset _,rfl,by simp, by simp⟩
  refine ⟨fun h => Nat.sInf_le (s := {i | reconciled u v n i}) h,fun h => ?_⟩
  obtain ⟨s,hs,t,ht,he,hd,hf⟩ := Nat.sInf_mem hn
  exact ⟨s,hs,t,ht,he,hd.trans h,hf⟩

theorem best_attained (n d : ℕ) :
    IsLeast (attainable u v n d) (best u v n d) := by
  let R := Finset.range n
  let f (a : Finset ℕ × Finset ℕ) := errors u v n a.1 a.2 / a.1.card
  let P := (R.powerset ×ˢ R.powerset).filter fun a =>
    a.1.card = a.2.card ∧ n-a.1.card ≤ d
  have hn : P.Nonempty := ⟨(R,R),by simp [P,R]⟩
  have he : attainable u v n d = ↑(P.image f) := by
    ext z
    simp only [attainable,mem_ofPred_eq,Finset.mem_coe,Finset.mem_image,P,
      Finset.mem_filter,Finset.mem_product,Finset.mem_powerset,Prod.exists]
    constructor
    · rintro ⟨s,hs,t,ht,he,hd,rfl⟩
      exact ⟨s,t,⟨⟨hs,ht⟩,he,hd⟩,rfl⟩
    rintro ⟨s,t,⟨⟨hs,ht⟩,he,hd⟩,rfl⟩
    exact ⟨s,hs,t,ht,he,hd,rfl⟩
  unfold best
  rw [he]
  have h := (P.image f).isLeast_min' (hn.image f)
  rw [h.csInf_eq]
  exact h

theorem exact_iff (n d : ℕ) : best u v n d = 0 ↔ removals u v n ≤ d := by
  have h := best_attained u v n d
  rw [← minimum_deletions]
  obtain ⟨s,hs,t,ht,he,hd,hf⟩ := h.1
  have hp : ∀ s t, 0 ≤ errors u v n s t := fun s t =>
    Finset.sum_nonneg fun _ _ => by split <;> norm_num
  constructor
  · intro h0
    refine ⟨s,hs,t,ht,he,hd,fun i hi => ?_⟩
    by_contra h'
    rw [hf] at h0
    have hl : 0 < errors u v n s t := by
      apply Finset.sum_pos' (fun _ _ => by split <;> norm_num)
      exact ⟨i, Finset.mem_range.mpr hi, by simp [h']⟩
    exact (div_pos hl (Nat.cast_pos.mpr (Nat.zero_le i |>.trans_lt hi))).ne h0.symm
  rintro ⟨a,ha,b,hb,hc,he',hh⟩
  have hz : errors u v n a b = 0 :=
    Finset.sum_eq_zero fun i hi => if_neg (not_not.mpr (hh i (Finset.mem_range.mp hi)))
  exact le_antisymm (h.2 (show (0:ℝ) ∈ attainable u v n d from
    ⟨a,ha,b,hb,hc,he',by rw [hz,zero_div]⟩)) (hf.symm ▸ div_nonneg (hp s t) (by positivity))

end
end Tidal.Letter.Scan
