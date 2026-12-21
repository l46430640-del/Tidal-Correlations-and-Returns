import Tidal.Balance.Measure

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

variable {h s t x : ℝ}

theorem squares_pos (hh : 2 ≤ h) : 0 < squares h := by
  refine lt_of_lt_of_le ?_ (bounds hh).1
  have : 0 < 2*h-1 := by linarith
  unfold approx
  positivity

theorem coarse (hh : 2 ≤ h) : squares h ∈ Icc (1/(h-0.44)) (1/(h-0.5)) := by
  have : 0 < h-0.5 := by linarith
  have : 0 < h-0.44 := by linarith
  refine ⟨le_trans ?_ (bounds hh).1,le_trans (bounds hh).2 ?_⟩ <;>
    unfold approx <;> field_simp <;> linarith

theorem squares_next (hh : 2 ≤ h) :
    squares h = 1/h^2+squares (h+1) := by
  have hs : HasSum (fun n : ℕ => 1/(h+↑(n+1:ℕ))^2) (squares (h+1)) := by
    convert! squares_sum (show 1 ≤ h+1 by linarith) using 1
    ext n
    push_cast
    ring
  let f (i : ℕ) := 1/(h+i)^2
  have ht : HasSum (fun i => f (i+1)) (squares (h+1)) := hs
  have hu : HasSum f (∑ i ∈ Finset.range 1, f i + squares (h+1)) := ht.sum_range_add
  simpa [f] using (squares_sum (show 1 ≤ h by linarith)).unique hu

private theorem residual (hx : 2 ≤ x) :
    1/x^2 - (approx 3 x - approx 3 (x+1)) =
      16/(x^2*(3*(2*x-1)^2+1)*(3*(2*x+1)^2+1)) := by
  have : 0 < x := by linarith
  rw [approx,approx,show 2*(x+1)-1=2*x+1 by ring]
  field_simp
  ring

private theorem delta (hh : 2 ≤ h) (hs : 0 ≤ s) :
    approx 3 h-approx 3 (h+s) ≤ squares h-squares (h+s) := by
  let R (x : ℝ) := squares x-approx 3 x
  have hm (x : ℝ) (hx : 2 ≤ x) : R (x+1)-R (x+s+1) ≤ R x-R (x+s) := by
    have hy : 2 ≤ x+s := by linarith
    have hi : 1/(x+s)^2 - (approx 3 (x+s)-approx 3 (x+s+1)) ≤
        1/x^2 - (approx 3 x-approx 3 (x+1)) := by
      rw [residual hx,residual hy]
      have : 0 < 2*x-1 := by linarith
      have : 0 < x := by linarith
      gcongr <;> linarith
    unfold R
    linarith only [hi,squares_next hx,squares_next hy]
  have hn (n : ℕ) : R (h+n)-R (h+n+s) ≤ R h-R (h+s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← add_assoc,add_right_comm (h+↑n) 1 s]
      exact (hm (h+n) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans ih
  have hv (x : ℝ) (hx : 2 ≤ x) : Tendsto (fun n : ℕ => R (x+n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sub_nonneg.mpr (bounds
      (show 2 ≤ x+n by linarith [Nat.cast_nonneg (α := ℝ) n])).1) (fun n => ?_)
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
        (show Tendsto (fun n : ℕ => x+n-0.5) atTop atTop from
          (tendsto_atTop_mono (fun n => by linarith)
            (tendsto_natCast_atTop_atTop (R := ℝ)))))
    have : 0 < 2*(x+n)-1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (sub_le_self _ (by unfold approx; positivity)).trans
      (coarse (by linarith [Nat.cast_nonneg (α := ℝ) n])).2
  have hu := le_of_tendsto ((hv h hh).sub (hv (h+s) (by linarith)))
    (show ∀ᶠ n : ℕ in atTop, R (h+n)-R (h+s+n) ≤ R h-R (h+s) from
      .of_forall (fun n => by rw [add_right_comm h s]; exact hn n))
  unfold R at hu
  linarith

set_option maxHeartbeats 800000 in
private theorem compare (hh : 3 ≤ h) (hs : 0 ≤ s) :
    s*approx 4 (h+s) ≤ (h-0.415)*(approx 3 h-approx 3 (h+s)) := by
  obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hh
  unfold approx
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- Increasing the past denominator cannot make a complete fan denser
on a phase set starting with a one. -/
theorem decrease (hh : 3 ≤ h) (hs : 0 ≤ s) (ht : t ∈ Icc (0:ℝ) 0.415) :
    (h+s)*bank (h+s) t ≤ h*bank h t := by
  have hx : 3 ≤ h+t := by linarith [ht.1]
  have hy : 2 ≤ h+t+s := by linarith
  have hi := (mul_le_mul_of_nonneg_left (bounds hy).2 hs).trans
    ((compare hx hs).trans (mul_le_mul_of_nonneg_left (delta (by linarith : 2 ≤ h+t) hs)
      (by linarith)))
  have hn := sub_nonneg.mpr (squares_anti (by linarith : 1 ≤ h+t)
    (le_add_of_nonneg_right hs))
  rw [bank,bank,add_right_comm h s]
  linarith only [hi,mul_nonneg (sub_nonneg.mpr ht.2) hn]

end
end Tidal.Balance
