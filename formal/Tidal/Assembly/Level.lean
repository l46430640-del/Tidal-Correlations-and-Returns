import Tidal.Assembly.Frequencies

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Spelling (peak peak_pos rate_pos)

variable {r α : ℝ} {j : ℕ}

theorem discount (j : ℕ) : 4/5*peak (j+1) < cutoff j :=
  ((mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ)/5 ≤ 6/5) (peak_pos _).le).trans_lt
    (one_more j)).trans_le (cutoff_bounds j).1

def level (r α : ℝ) := ⌈log (r/α)/Spelling.rate⌉₊

theorem level_le (hr : 0 < r) (ha : 0 < α) :
    level r α ≤ j ↔ r*exp (-Spelling.rate*j) ≤ α := by
  rw [level,Nat.ceil_le,div_le_iff₀ rate_pos,log_div hr.ne' ha.ne',
    ← log_le_log_iff (show 0 < r*exp (-Spelling.rate*j) by positivity) ha,
    log_mul hr.ne' (exp_pos _).ne',log_exp]
  constructor <;> intro <;> linarith

theorem level_pos (ha : 0 < α) (hr : α < r) : 0 < level r α :=
  Nat.ceil_pos.mpr (div_pos (log_pos ((one_lt_div ha).mpr hr)) rate_pos)

/-- The two integers differ by at most one. -/
theorem adjacent (ha : 0 < α) :
    level (1/2) α ≤ level 0.92 α ∧ level 0.92 α ≤ level (1/2) α+1 := by
  have hi (r : ℝ) (hr : 0 < r) := (level_le hr ha (j := level r α)).mp le_rfl
  constructor
  · apply (level_le (by norm_num) ha).mpr
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/2 ≤ 0.92) (exp_pos _).le).trans
      (hi _ (by norm_num))
  apply (level_le (by norm_num) ha).mpr
  rw [Nat.cast_succ,mul_add,mul_one,exp_add]
  have hp := (exp_pos (-Spelling.rate*level (1/2) α)).le
  linarith only [hi (1/2) (by norm_num),hp,mul_le_mul_of_nonneg_left Alternation.exponent.2 hp]

theorem level_required (ha : α ∈ Ioo (0:ℝ) (1/2)) (hj : level (1/2) α = j+1) :
    α < cutoff j := by
  rw [cutoff]
  split
  · exact ha.2
  next h =>
    have hl : α < 1/2*exp (-Spelling.rate*j) :=
      lt_of_not_ge fun he => (show ¬level (1/2) α ≤ j by omega) ((level_le (by norm_num) ha.1).mpr he)
    exact hl.trans_le ((max_le_iff.mp (charge_bounds (Nat.pos_of_ne_zero h)).1).2)

theorem level_enough (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    4/5*peak (level 0.92 α) ≤ α := by
  have hj := level_pos ha.1 (ha.2.trans (by norm_num : (1:ℝ)/2 < 0.92))
  exact (charge_bounds hj).2.trans
    ((min_le_right ..).trans ((level_le (by norm_num) ha.1).mp le_rfl))

/-- The uniform additive error comes only from rounding the levels. -/
theorem level_remainder (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    2*(log (1/α)/Spelling.rate)-1.5 ≤ 2*(level (1/2) α:ℝ) ∧
      2*(level 0.92 α:ℝ) ≤ 2*(log (1/α)/Spelling.rate)+1.83 := by
  have hl : log ((1:ℝ)/2) ≥ -0.75*Spelling.rate := by
    rw [one_div,log_inv]
    linarith only [log_two_lt_d9,Alternation.digits.1]
  have hu : log 0.92 ≤ -0.085*Spelling.rate := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 0.92),Alternation.digits.2]
  have hp : 0 ≤ log (0.92/α)/Spelling.rate :=
    div_nonneg (log_nonneg ((one_le_div ha.1).mpr (by linarith [ha.2]))) rate_pos.le
  have hn := Nat.ceil_lt_add_one hp
  have hm := Nat.le_ceil (log (1/2/α)/Spelling.rate)
  change log _/_ ≤ (level (1/2) α:ℝ) at hm
  change (level 0.92 α:ℝ) < log _/_+1 at hn
  rw [log_div (by norm_num) ha.1.ne'] at hm hn
  rw [log_div one_ne_zero ha.1.ne',log_one]
  rw [div_le_iff₀ rate_pos] at hm
  have hh := (lt_div_iff₀ rate_pos).mp (sub_lt_iff_lt_add.mpr hn)
  constructor <;> apply le_of_mul_le_mul_right _ rate_pos <;>
    linarith only [hl,hu,hh,hm,div_mul_cancel₀ (0-log α) rate_pos.ne']

end
end Tidal.Letter.Assembly
