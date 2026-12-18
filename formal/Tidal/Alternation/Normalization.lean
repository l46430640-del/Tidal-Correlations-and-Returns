import Tidal.Alternation.RatioBound

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation Subsequence
open Deviation (bit median)
open Spelling (peak)
open scoped Classical

variable {x t : ℝ}

theorem cut_range : median ∈ Icc (41421/100000:ℝ) (4143/10000) := by
  unfold median
  constructor <;> nlinarith [sqrt_nonneg (2:ℝ),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem centered (hx : 12/5 ≤ x) :
    (x-1/2)*squares x ∈ Icc (977/1000:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := bounds (x := x) (by linarith)
  have hp : 0 ≤ x-1/2 := by linarith
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hp)
    rw [approx,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (x-12/5),hx]
  refine (mul_le_mul_of_nonneg_left h₂ hp).trans ?_
  rw [approx,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only

private theorem far {x : ℝ} (hx : 29/10 ≤ x) :
    9857/10000 ≤ (x-1/2)*squares x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (bounds (x := x) (by linarith)).1 (show 0 ≤ x-1/2 by linarith))
  rw [approx,← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (x-29/10),hx]

/-- The lower bound for the centered sum improves away from the
left endpoint. Use the improvement only on the side that needs it. -/
private theorem shifted (hx : x ∈ Icc (12/5:ℝ) 3) (ht : t ∈ I) :
    (1+t*median)*squares (x+t) ∈ Icc (114/125*squares x) (41/40*squares x) := by
  let L := x-1/2
  have hl : 19/10 ≤ L := by unfold L; linarith [hx.1]
  have hu : L ≤ 5/2 := by unfold L; linarith [hx.2]
  have hp := ht.1
  have hv : 0 < L := by linarith
  have he := mul_le_mul_of_nonneg_left hl hp
  have hh := mul_le_mul_of_nonneg_left hu hp
  have hi := mul_le_mul_of_nonneg_right ht.2 hv.le
  have hj := mul_le_mul_of_nonneg_right cut_range.1 (mul_nonneg hp hv.le)
  have hk := mul_le_mul_of_nonneg_right cut_range.2 (mul_nonneg hp hv.le)
  have hm := mark.1
  have ha : 0 ≤ (1+t*median)*L := by positivity
  obtain ⟨a,b⟩ := centered hx.1
  obtain ⟨c,d⟩ := centered (x := x+t) (by linarith [hx.1])
  rw [show x+t-1/2 = L+t by unfold L; ring] at c d
  change 977/1000 ≤ L*squares x at a
  change L*squares x ≤ 1 at b
  have h₁ := mul_le_mul_of_nonneg_left b (show 0 ≤ L+t by positivity)
  have h₂ := mul_le_mul_of_nonneg_left d ha
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < L*(L+t) by positivity)
    rcases le_or_gt t (1/2) with hs|hs
    · linarith only [h₁,mul_le_mul_of_nonneg_left c ha,hj,he,hp,hv,
        mul_le_mul_of_nonneg_right hs hv.le]
    have hf := far (x := x+t) (by linarith [hx.1])
    rw [show x+t-1/2 = L+t by unfold L; ring] at hf
    linarith only [h₁,mul_le_mul_of_nonneg_left hf ha,hj,he,hi,hp,hv]
  apply le_of_mul_le_mul_left _ (show 0 < L*(L+t) by positivity)
  rcases le_or_gt L (12/5) with hs|hs
  · linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ L+t by positivity),
      h₂,hk,mul_le_mul_of_nonneg_left hs hp,hp,hv]
  have hf : 9857/10000 ≤ L*squares x := far (by unfold L at hs; linarith)
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ L+t by positivity),
    h₂,hk,hh,hi,hp,hv]

private theorem initial (ht : t ∈ I) (hx : x ∈ J) (hm : median < x) :
    (1+t*median)*push true (kernel t) x ∈
      Icc (114/125*push true (kernel 0) x) (41/40*push true (kernel 0) x) := by
  rw [ones ht hx,ones (by simp [I] : (0:ℝ) ∈ I) hx,firstYes,if_neg hm.not_ge,add_zero]
  have hk := shifted (x := (↑(1:ℕ):ℝ)+1+x) (by
    push_cast
    constructor <;> linarith [cut_range.1,hx.2]) ht
  have hp : 0 ≤ (1+x)/2 := by linarith [hx.1]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hk.1 hp,mul_le_mul_of_nonneg_left hk.2 hp]

/-- Conditioning on the first one nearly removes the past.
One inverse step suffices for the bound, regardless of the word length. -/
theorem normalized (ht : t ∈ I) (k : ℕ) :
    (1+t*median)*score t (stroke (k+1)) ∈
      Icc (114/125*score 0 (stroke (k+1))) (41/40*score 0 (stroke (k+1))) := by
  have h₀ : (0:ℝ) ∈ I := by simp [I]
  cases k with
  | zero =>
    have he : 0 < 1+t*median := by have := ht.1; have := mark.1; positivity
    rw [base_score ht,base_score h₀,zero_mul,add_zero,div_one,← mul_div_assoc (1+t*median),
      mul_div_cancel₀ _ he.ne']
    have : 0 ≤ median/(2*log 2) := div_nonneg mark.1.le (mul_pos two_pos log_two_pos).le
    constructor <;> linarith
  | succ k =>
    have ha := measurable false (stroke_meas (k+1))
    rw [recurrence,score,score,move (test ht) _ ha,move (test h₀) _ ha,
      ← integral_const_mul,← integral_const_mul,← integral_const_mul]
    have hn : ∀ᵐ x ∂γ, x ≠ median := by simp [ae_iff]
    have hi := (pushed (test ht) true).integrable.integrableOn (s := prepend false (stroke (k+1)))
    have hj := (pushed (test h₀) true).integrable.integrableOn (s := prepend false (stroke (k+1)))
    have he : ∀ᵐ x ∂γ.restrict (prepend false (stroke (k+1))), x ∈ J ∧ median < x := by
      filter_upwards [ae_restrict_mem ha,ae_restrict_of_ae ae_gaussMeasure_mem_unit,
        ae_restrict_of_ae hn] with x hx hu hm
      exact ⟨hu,lt_of_le_of_ne (le_of_not_gt (by simpa [bit] using hx.1)) hm.symm⟩
    exact ⟨integral_mono_ae (hj.const_mul _) (hi.const_mul _)
      (he.mono fun _ h => (initial ht h.1 h.2).1),
      integral_mono_ae (hi.const_mul _) (hj.const_mul _)
      (he.mono fun _ h => (initial ht h.1 h.2).2)⟩

end
end Tidal.Alternation
