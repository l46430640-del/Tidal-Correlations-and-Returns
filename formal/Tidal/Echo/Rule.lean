import Tidal.Echo.Insertion

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open Deviation (bit median)
open scoped Classical ENNReal

open Crossover (Base size size_pos)

/-! A discrepancy of a single era length either passes unnoticed
or changes exactly one interval of successive, alternating bits. -/

open Letter (bits)
variable {x y : ℝ} {i j : ℕ}

theorem off_mark (h : Base x) (i : ℕ) : Good (gaussMap^[i] x) := by
  obtain ⟨k,hh,hk⟩ := (h.safe.and (eventually_ge_atTop i)).exists
  have he := ((show 0 < 1/size k^2 from by have := size_pos k; positivity)).trans_le
    (hh i hk).2.2
  exact ⟨(h.typical.1.iter _).1,sub_ne_zero.mp (abs_pos.mp he)⟩

theorem rule (h : Base x) (i : ℕ) :
    bits x i = letter (digit x i) (bits x (i+1)) := by
  have ht : 1 ≤ digit x i := by rw [← h.typical.1.nat_digit]; exact (digits x i).pos
  have he : add (digit x i) (gaussMap^[i+1] x) = gaussMap^[i] x := by
    rw [add,gaussInv,← h.typical.1.reciprocal i,one_div_one_div]
  simpa only [he,bits] using (side ht (off_mark h (i+1))).2

theorem propagation (hx : Base x) (hy : Base y) (he : digit x i = digit y i) :
    bits x i ≠ bits y i ↔ digit x i = 2 ∧ bits x (i+1) ≠ bits y (i+1) := by
  rw [rule hx i,rule hy i,← he]
  by_cases ht : digit x i = 2
  · simp [letter,ht]
  simp [letter,ht]

theorem after (hx : Point x) (hy : Point y)
    (he : ∀ i ≥ j, digit x i = digit y i) : gaussMap^[j] x = gaussMap^[j] y := by
  refine (hx.iter j).code.symm.trans (Eq.trans ?_ (hy.iter j).code)
  apply congrArg gaussCode
  funext i
  apply PNat.eq
  rw [(hx.iter j).nat_digit,(hy.iter j).nat_digit]
  simpa [digit,Function.iterate_add_apply] using he (i+j) (by omega)

theorem one_change (hx : Base x) (hy : Base y)
    (h : ∀ k, k ≠ j → digit x k = digit y k) (i : ℕ) :
    bits x i ≠ bits y i ↔ i ≤ j ∧ bits x j ≠ bits y j ∧ ∀ k, i ≤ k → k < j → digit x k = 2 := by
  rcases le_or_gt i j with hi|hi
  · induction hi using Nat.decreasingInduction with
    | self => simp; intro _ _ _ _; omega
    | of_succ i hi ih =>
      rw [propagation hx hy (h _ hi.ne),ih]
      exact ⟨fun e => ⟨hi.le,e.2.2.1,fun k hk hk' =>
        (eq_or_lt_of_le hk).elim (by rintro rfl; exact e.1) (fun h' => e.2.2.2 k h' hk')⟩,
        fun e => ⟨e.2.2 i le_rfl hi,hi,e.2.1,fun k hk => e.2.2 k (by omega)⟩⟩
  have hh := after hx.typical.1 hy.typical.1 (j := i) fun k hk => h k (by omega)
  simp [bits,hh,hi.not_ge]

end
end Tidal.Echo
