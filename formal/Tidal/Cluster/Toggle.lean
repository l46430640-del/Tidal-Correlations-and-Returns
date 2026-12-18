import Tidal.Cluster.Band
import Tidal.Cluster.Option

open Set Filter Topology Real MeasureTheory
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Letter (bits)

variable {v : ℕ → Bool} {x y z T δ : ℝ} {a w n s : ℕ} {C : Set ℝ} {b : Bool}

theorem Band.protected (h : Band v s δ C) (hd : radius x a T ≤ δ*mesh x n)
    (hy : y ∈ Cluster.fan x n C) :
    3 ≤ digit y n ∧ ∃ b, ∀ z, Point z → |y-z| ≤ 8*radius x a T →
      Agree n x z ∧ gaussMap^[n] z ∈ shade v s b := by
  have hc := h.sub hy.2.2
  obtain ⟨b,hb⟩ := h.color _ hy.2.2
  have ht := hb _ (hy.1.iter n) (by rw [sub_self,abs_zero]; have := h.pos; positivity)
  refine ⟨(shade_digit ht).1,b,?_⟩
  intro z hz hh
  obtain ⟨ha,hu⟩ := near_tail h.pos hd hy hz hh
    ⟨by linarith only [h.small,hc.1],by linarith only [h.small,hc.2]⟩
  exact ⟨ha,hb _ (hz.iter n) hu⟩

theorem Block.tall (h : Block (stencil w v) x a n) (hp : a+w < n) :
    400000000 ≤ digit x (a+w) :=
  h.high ⟨Nat.le_add_right ..,hp⟩ (by simp [stencil])

/-- The first bit beyond the word can be either color. Exactly
one of the two base records stops matching at that bit. -/
theorem toggle (hx : Base x) (hy : Base y) (ha : Agree (a+w) x y)
    (hb : Block (stencil w v) x a (a+w+(s+1)))
    (hs : gaussMap^[a+w] y ∈ shade v s b)
    (ht : First (differs x y) (gap x y)) :
    Echo.splitAt x y = a+w ∧ a+w+(s+1) ≤ gap x y ∧
    (gap x y = a+w+(s+1) ↔ bits x (a+w+(s+1)) ≠ b) := by
  have h₁ := hb.tall (by omega)
  obtain ⟨h₂,h₃⟩ := shade_digit hs
  have hh := past hx hy ha (by omega) h₂
  have he : ∀ i < a+w+(s+1), ¬ differs x y i := by
    intro i hi
    apply not_not.mpr
    by_cases h : i ≤ a+w
    · exact hh.2 i h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a+w+1 ≤ i by omega)
    refine (hb.letter hx hi).trans (Eq.symm ?_)
    change Subsequence.letter y _ = _
    rw [Subsequence.letter_tail,Function.iterate_succ_apply']
    exact hs.1.2 i (by omega)
  have hh' : bits y (a+w+(s+1)) = b := by
    change Subsequence.letter y _ = _
    rw [Subsequence.letter_tail]
    exact hs.2
  refine ⟨Scale.split_eq hx.typical.1 hy.typical.1 ha (by omega),
    le_of_not_gt (fun hu => he _ hu ht.1),?_⟩
  rw [← hh']
  exact ⟨fun h => h ▸ ht.1,fun h => first_eq (P := differs x y) ⟨h,he⟩⟩

theorem Delay.next_bit (hx : Base x) {j : ℕ} (hd : Delay x n j) :
    bits x n = decide (j ≠ 0) := by
  cases j with
  | zero =>
    rw [Echo.rule hx,show digit x n = 1 from hd.2]
    simp [Echo.letter]
  | succ j =>
    simpa using Pattern.digit_true hx (hd.1 n ⟨le_rfl,by omega⟩)

end
end Tidal.Cluster
