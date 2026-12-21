import Tidal.Balance.Light

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open Warning (error)

variable {j : ℕ} {α : ℝ}

/-- The half-error obstruction precedes the first three-way ambiguity. -/
def critical : ℕ → ℝ
  | 0 => 1/2
  | j+1 => error (j+1)

theorem critical_eq (hj : 0 < j) : critical j = error j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rfl

theorem critical_pos (j : ℕ) : 0 < critical j := by
  cases j
  · norm_num [critical]
  exact price_pos (Nat.succ_pos _)

theorem decreasing : StrictAnti critical := by
  apply strictAnti_nat_of_succ_lt
  intro n
  cases n with
  | zero =>
    have hh := (price_range (Nat.succ_pos 0)).2
    rw [Spelling.first_peak] at hh
    change error 1 < 1/2
    linarith only [hh,Spelling.threshold.1.2]
  | succ i => exact price_step (Nat.succ_pos i)

theorem critical_zero : Tendsto critical atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 13/20) (by norm_num : (13/20:ℝ) < 1)).const_mul 2
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun i => (critical_pos i).le) _ ht
  filter_upwards [eventually_gt_atTop 0] with i hi
  rw [critical_eq hi]
  linarith only [(price_range hi).2,(Spelling.bounds i).2,Spelling.peak_pos i]

/-- First affordable error level, including the equality case. -/
def index (α : ℝ) := sInf {i | critical i ≤ α}

theorem index_le (ha : 0 < α) : index α ≤ j ↔ critical j ≤ α := by
  constructor
  · have h : Set.Nonempty {i | critical i ≤ α} := (critical_zero.eventually_le_const ha).exists
    exact fun hj => (decreasing.antitone hj).trans (Nat.sInf_mem h)
  exact fun hj => Nat.sInf_le hj

theorem index_pos (ha : α ∈ Ioo (0:ℝ) (1/2)) : 0 < index α :=
  lt_of_not_ge fun hh => ha.2.not_ge ((index_le ha.1).mp hh)

theorem index_eq (ha : 0 < α) :
    index α = j+1 ↔ α ∈ Ico (error (j+1)) (critical j) := by
  change index α = j+1 ↔ critical (j+1) ≤ α ∧ α < critical j
  rw [← index_le ha,lt_iff_not_ge,← index_le ha]
  omega

theorem at_critical (hj : 0 < j) : index (error j) = j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact (index_eq (price_pos hj)).mpr ⟨le_rfl,decreasing (Nat.lt_succ_self i)⟩

end
end Tidal.Balance
