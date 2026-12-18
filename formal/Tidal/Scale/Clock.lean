import Tidal.Scale.Chart
import Tidal.Scale.Margins

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {x y A σ ε : ℝ} {l m : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {n k : ℕ}

theorem advance_length (x : ℝ) (n : ℕ) :
    4 ≤ Q x (n+2)^2 * len x n := by
  have hp := Q_pos x n
  have hq := W_pos x n
  rw [volume_eq,mul_one_div,le_div_iff₀ (mul_pos hp hq)]
  exact le_trans (by nlinarith [sq_nonneg (Q x n-W x n)] :
    4 * (Q x n*W x n) ≤ (Q x n+W x n)^2)
    (pow_le_pow_left₀ (add_pos hp hq).le (advance_two x n) 2)

structure Separation (x y ε : ℝ) : Prop where
  left : Point x
  right : Point y
  positive : 0 < ε
  lower : 3/2 * ε ≤ |x-y|
  upper : |x-y| ≤ 6*ε

theorem Calibrated.separation (h : Calibrated A σ E f) (hl : l ∈ E) (hm : m ∈ E) (he : l ≠ m) :
    Separation (f l) (f m) |m-l| := by
  obtain ⟨ha,hb⟩ := h.bounds hl hm
  rw [abs_sub_comm (f m)] at ha hb
  exact ⟨(h.2.2 _ hl).1,(h.2.2 _ hm).1,abs_pos.mpr (sub_ne_zero.mpr he.symm),ha,hb⟩

namespace Separation

theorem near (h : Separation x y ε) : Streak.Near 6 x y ε :=
  ⟨by norm_num,h.left,h.right,h.positive,by linarith [h.positive,h.lower],h.upper⟩

theorem shell (h : Separation x y ε) (ha : Agree n x y) (hd : digit x n ≠ digit y n) :
    ε * Q x n ^ 2 ≤ 2/3 ∧ len x (n+3) ≤ 4 * ε ∧ 1/8 ≤ ε * Q x (n+3) ^ 2 := by
  have hv : len x (n+3) ≤ 4 * ε := by
    linarith only [protected_sum h.left h.right hd,h.upper,len_pos y (n+3)]
  refine ⟨?_,hv,?_⟩
  · have ht := h.lower.trans ((Watch.diameter h.left h.right ha).trans (len_bounds ..).2)
    linarith only [(le_div_iff₀ (pow_pos (Q_pos ..) 2)).mp ht]
  have hp := Q_pos x (n+3)
  have ht := (len_bounds x (n+3)).1.trans hv
  linarith only [(div_le_iff₀ (by positivity)).mp ht]

theorem window (h : Separation x y ε) (ha : Agree n x y) (hd : digit x n ≠ digit y n) :
    ε * Q x n ^ 2 < 1 ∧ 1 ≤ ε * Q x (n+5) ^ 2 := by
  obtain ⟨hl,hv,_⟩ := h.shell ha hd
  refine ⟨hl.trans_lt (by norm_num),?_⟩
  have hb := (advance_length x (n+3)).trans
    (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
  change 4 ≤ Q x (n+5)^2 * (4*ε) at hb
  linarith only [hb]

/-- The continuant alarm is always strictly after the count split,
by at most five positions. -/
theorem locate (h : Separation x y ε) :
    alarm x ε ∈ Icc (splitAt x y+1) (splitAt x y+5) := by
  obtain ⟨ha,hd,_⟩ := h.near.spec
  obtain ⟨hl,hu⟩ := h.window ha hd
  obtain ⟨hg,he⟩ := Streak.alarm_first x h.positive
  refine ⟨Nat.succ_le_iff.mpr (lt_of_not_ge fun hi => hl.not_ge (hg.trans ?_)),
    le_of_not_gt fun hi => he _ hi hu⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Q_pos ..).le (Q_mono x hi) _) h.positive.le

end Separation

end
end Tidal.Scale
