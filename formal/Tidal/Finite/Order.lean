import Tidal.Counting.Observe

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse BianchiIX
open scoped Classical

variable {a : Train} {θ : ℝ → ℝ} {J i k : ℕ} {δ t s : ℝ}

theorem cap (a : Train) (j : ℕ) : crest a j ∈ arc a j :=
  right_mem_Icc.mpr ((contains a j).1.trans (contains a j).2)

theorem before_cap (hi : i ≤ J) (ht : t ∈ arc a i) : t ≤ crest a J := by
  rcases hi.eq_or_lt with rfl|h
  · exact ht.2
  exact arc_order h ht (cap a J)

theorem locate (ht : t ∈ Icc (a.z 0) (crest a J)) : ∃ i ≤ J, t ∈ arc a i := by
  obtain ⟨i,hi⟩ := Pulse.cover ht.1
  by_cases h : i ≤ J
  · exact ⟨i,h,hi⟩
  have he := le_antisymm ht.2 (arc_order (not_le.mp h) (cap a J) hi)
  exact ⟨J,le_rfl,he.symm ▸ cap a J⟩

structure Piece (a : Train) (θ : ℝ → ℝ) (δ : ℝ) (J : ℕ) : Prop where
  zero : a.z 0 = 0
  test : ∀ i ≤ J, Through a i θ δ

namespace Piece
variable (p : Piece a θ δ J)
include p

theorem block (hi : i ≤ J) (ht : t ∈ arc a i) : t ∈ Icc 0 (crest a J) :=
  ⟨p.zero.ge.trans (((zeroes a).monotone (Nat.zero_le _)).trans (arc_slot ht).1),before_cap hi ht⟩

theorem order (hi : i ≤ J) (hik : i < k) (ht : t ∈ arc a i) (hs : s ∈ arc a k)
    (he : event (body a θ t)) : t < s :=
  ((p.test i hi).interior ht he).trans_le (arc_order hik (cap a i) hs)

theorem interlace (hi : i ≤ J) (hk : k ≤ J) (ht : Pass a i θ t) (hs : Ended a k θ s) :
    (t < s ↔ i ≤ k) ∧ (s < t ↔ k < i) := by
  rcases lt_trichotomy i k with he|rfl|he
  · have h := p.order hi he ht.1 hs.1 (.inl ht.2)
    exact ⟨iff_of_true h he.le,iff_of_false h.not_gt he.not_gt⟩
  · have h := (p.test i hi).earlier ht hs
    exact ⟨iff_of_true h le_rfl,iff_of_false h.not_gt (lt_irrefl _)⟩
  have h := p.order hk he hs.1 ht.1 (.inr hs.2)
  exact ⟨iff_of_false h.not_gt he.not_ge,iff_of_true h he⟩

theorem count {m n : ℕ} (hm : m ≤ J) (hn : n ≤ J)
    (ht : Ended a m θ t) (hs : Ended a n θ s) :
    {u | u ∈ Ioo t s ∧ passage (body a θ u)}.ncard = n-m := by
  have he (i : ℕ) (hi : i ∈ Ioc m n) : ∃ u, Pass a i θ u :=
    ((p.test i (hi.2.trans hn)).passage_once (ne_of_gt ((Nat.zero_le m).trans_lt hi.1))).exists
  choose f hf using he
  have hh : (Ioc m n).ncard = n-m := by
    rw [← Nat.card_Ioc,← Set.ncard_coe_finset]
    simp
  rw [← hh]
  symm
  refine Set.ncard_congr f ?_ ?_ ?_
  · intro i hi
    have hu := hi.2.trans hn
    exact ⟨⟨(p.interlace hu hm (hf i hi) ht).2.mpr hi.1,
      (p.interlace hu hn (hf i hi) hs).1.mpr hi.2⟩,(hf i hi).2⟩
  · intro i j hi hj hij
    rcases lt_trichotomy i j with h|h|h
    · exact ((p.order (hi.2.trans hn) h (hf i hi).1 (hf j hj).1 (.inl (hf i hi).2)).ne hij).elim
    · exact h
    exact ((p.order (hj.2.trans hn) h (hf j hj).1 (hf i hi).1 (.inl (hf j hj).2)).ne hij.symm).elim
  rintro u ⟨⟨h₁,h₂⟩,h₃⟩
  obtain ⟨i,hi,hu⟩ := locate (show u ∈ Icc (a.z 0) (crest a J) from
    ⟨p.zero.le.trans ((p.block hm ht.1).1.trans h₁.le),h₂.le.trans (before_cap hn hs.1)⟩)
  have hp : Pass a i θ u := ⟨hu,h₃⟩
  have hw : i ∈ Ioc m n := ⟨(p.interlace hi hm hp ht).2.mp h₁,(p.interlace hi hn hp hs).1.mp h₂⟩
  exact ⟨i,hw,(p.test i hi).single (hf i hw) hp⟩

end Piece

end
end Tidal.Finite
