import Tidal.Streak.Alarm
import Tidal.Streak.Twos

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)

theorem center : 2/5 < median ∧ median < 3/7 := by
  unfold median
  have he := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor <;> nlinarith [sqrt_nonneg (2:ℝ)]

variable {x y L ε : ℝ} {i p : ℕ}

theorem in_two (ht : |x-median| ≤ 1/20) : digit x 0 = 2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have hx : 1/3 < x := by linarith [center.1]
  have hy : x < 1/2 := by linarith [center.2]
  have hp : 0 < x := lt_trans (by norm_num) hx
  change ⌊1/x⌋₊ = 2
  rw [Nat.floor_eq_iff (by positivity),Nat.cast_ofNat,le_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

theorem through (ht : bit x ≠ bit y) : |x-median| ≤ |x-y| := by
  rw [abs_le]
  by_cases hx : x < median
  · have hy : median ≤ y := le_of_not_gt fun hh =>
      ht ((decide_eq_true hx).trans (decide_eq_true hh).symm)
    constructor <;> linarith [neg_le_abs (x-y),abs_nonneg (x-y)]
  have hy : y < median := of_not_not fun hh =>
    ht ((decide_eq_false hx).trans (decide_eq_false hh).symm)
  constructor <;> linarith [le_abs_self (x-y),abs_nonneg (x-y)]

theorem terminal (ht : bit x ≠ bit y) (hd : digit x 0 ≠ digit y 0) :
    1/20 < |x-y| := by
  by_contra! hh
  have hx := in_two ((through ht).trans hh)
  rw [abs_sub_comm] at hh
  exact hd (hx.trans (in_two ((through (Ne.symm ht)).trans hh)).symm)

theorem Near.reached (h : Near L x y ε) (ha : Agree p x y)
    (hb : bits x p ≠ bits y p) (hd : digit x p ≠ digit y p) :
    m ε - time x p ≤ log (80*L) := by
  have hf := Watch.expansion_bounds h.left h.right ha
  have ht : 1/20 < |gaussMap^[p] x-gaussMap^[p] y| := terminal hb hd
  have hp := h.pos
  have hl := one_pos.trans_le h.bound
  have h₁ := ht.trans_le (hf.2.trans (mul_le_mul_of_nonneg_left h.upper (by positivity)))
  have h₂ : 1 < exp (time x p) * (80*L) * ε := by linarith only [h₁]
  have h₃ := log_lt_log one_pos h₂
  rw [log_one,log_mul (by positivity) hp.ne',log_mul (exp_pos _).ne' (by positivity),log_exp] at h₃
  unfold m
  linarith only [h₃]

/-- When lengths separate later, bit separation continues uninterrupted.
The timing correction is exactly linear in the duration, to bounded error. -/
theorem Near.band (h : Near L x y ε) (hx : Base x) (hy : Base y)
    (hi : i ≤ splitAt x y) (hb : bits x i ≠ bits y i) :
    Run (bits x) (bits y) (digit x) (digit y) i (splitAt x y) ∧
    |m ε - time x i - rate * (splitAt x y - (i:ℝ))| ≤ log (80*L)+2*log 2 := by
  have hu := run hx hy h.spec.1 hb
  have hl := one_pos.trans_le h.bound
  have h₁ := h.reached h.spec.1 (hu.1 _ ⟨hi,le_rfl⟩) h.spec.2.1
  have h₂ := abs_le.mp (timing h.left hi (twin h.left h.right h.spec.1 hb))
  have h₃ := log_le_log hl (show L ≤ 80*L by linarith)
  refine ⟨hu,abs_le.mpr ?_⟩
  constructor <;> linarith only [h.clock.1,h₁,h₂.1,h₂.2,h₃]

theorem Near.ceiling (h : Near L x y ε)
    (hi : i ≤ splitAt x y) (hb : bits x i ≠ bits y i) :
    rate * (splitAt x y - (i:ℝ)) ≤ m ε - time x i + log L + 2*log 2 := by
  have ht := timing h.left hi (twin h.left h.right h.spec.1 hb)
  linarith only [(abs_le.mp ht).1,h.clock.1]

end
end Tidal.Streak
