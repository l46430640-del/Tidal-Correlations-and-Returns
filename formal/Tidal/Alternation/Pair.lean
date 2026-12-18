import Tidal.Alternation.Insert

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation Subsequence
open Deviation (mbit bit median)
open Fresh (spell)
open scoped Classical

def adjacent (t : ℝ) := push true (push true (kernel t))
def separate (t : ℝ) := push true (push false (push true (kernel t)))

variable {t x : ℝ}

theorem single (ht : t ∈ I) (hx : x ∈ J) (hb : bit x = true ∨ 1/2 ≤ x) :
    adjacent t x ≤ separate t x := by
  have h : branch (firstYes x) x ≤ 2/5 := by
    have := hx.1
    rw [branch,gaussInv]
    rcases hb with h|h
    · have hm : x < median := of_decide_eq_true h
      rw [firstYes,if_pos hm.le]
      norm_num
      field_simp
      linarith
    have he : (1:ℝ) ≤ firstYes x := by unfold firstYes; split <;> norm_num
    field_simp
    linarith
  have hn : 0 ≤ residue (branch (firstYes x) x) := by
    unfold residue
    nlinarith [(branch_open hx (firstYes x)).1]
  exact sub_nonneg.mp ((mul_nonneg (mul_nonneg (by linarith [hx.1]) (credit_pos ht).le)
    hn).trans (insert ht hx))

private theorem pair (hx : x ∈ J) (hs : x < median) :
    let R := fun y => residue (branch (firstYes y) y)
    0 ≤ (branch 0 x)^2 * R (branch 0 x) + (branch 1 x)^2 * R (branch 1 x) := by
  have h0 : median < branch 0 x := (beyond hx _).mpr (by norm_num; linarith [hx.2,mark.1])
  have h1 : median < branch 1 x := (beyond hx _).mpr (by norm_num; linarith)
  have : x ≤ 1/2 := by
    unfold median at hs
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hp := hx.1
  dsimp only [firstYes]
  rw [if_neg h0.not_ge,if_neg h1.not_ge]
  suffices x/((2+x)*(5+2*x)^2) ≤ (1-x)/((1+x)*(3+2*x)^2) by
    rw [← sub_nonneg] at this
    convert this using 1
    norm_num [residue,branch,gaussInv]
    field_simp
    ring
  gcongr <;> linarith

/-- The only potentially negative contribution has inverse digit two.
It has exactly the same subsequent bits as the contribution of digit one. -/
theorem both (ht : t ∈ I) (hx : x ∈ J) (hs : x < median) :
    weight 0 x * adjacent t (branch 0 x) + weight 1 x * adjacent t (branch 1 x) ≤
    weight 0 x * separate t (branch 0 x) + weight 1 x * separate t (branch 1 x) := by
  let R := fun y => residue (branch (firstYes y) y)
  have h (j : ℕ) :
      (1+x)/2 * credit t * ((branch j x)^2 * R (branch j x)) ≤
      weight j x * separate t (branch j x) - weight j x * adjacent t (branch j x) := by
    have hh := mul_le_mul_of_nonneg_left (insert ht (branch_open hx j))
      (positive (Ioo_subset_Icc_self hx) j).le
    rw [← mul_assoc,← mul_assoc,factor hx,mul_sub] at hh
    refine le_trans (le_of_eq ?_) hh
    unfold R
    ring
  have h' := mul_nonneg (mul_nonneg (show 0 ≤ (1+x)/2 by linarith [hx.1])
    (credit_pos ht).le) (pair hx hs)
  rw [mul_add] at h'
  change 0 ≤ (1+x)/2 * credit t * ((branch 0 x)^2 * R (branch 0 x)) +
    (1+x)/2 * credit t * ((branch 1 x)^2 * R (branch 1 x)) at h'
  linarith only [h 0,h 1,h']

end
end Tidal.Alternation
