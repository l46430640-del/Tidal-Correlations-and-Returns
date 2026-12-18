import Tidal.Recurrence.Strip

open Set Filter Topology Real
namespace Tidal.Mixing
noncomputable section
open BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! Reverse one Gauss step. The tail of the digit distribution
telescopes. Its slope is at most 1/4 on the closed unit interval. -/

abbrev I := Icc (0:ℝ) 1
abbrev J := Ioo (0:ℝ) 1
abbrev γ := gaussMeasure

def branch (j : ℕ) := gaussInv ((j:ℝ)+1)
def tail (j : ℕ) (x : ℝ) := (1+x)/((j:ℝ)+1+x)
def weight (j : ℕ) (x : ℝ) := tail j x-tail (j+1) x

variable {x y : ℝ} {j : ℕ}

theorem branch_mem (hx : x ∈ I) (j : ℕ) : branch j x ∈ I := by
  unfold branch gaussInv
  have := hx.1
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩

theorem branch_open (hx : x ∈ J) (j : ℕ) : branch j x ∈ J := by
  unfold branch gaussInv
  have := hx.1
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩

theorem branch_meas (j : ℕ) : Measurable (branch j) :=
  (measurableEmbedding_gaussInv _).measurable

theorem weight_meas (j : ℕ) : Measurable (weight j) := by
  unfold weight tail
  fun_prop

theorem formula (hx : x ∈ I) (j : ℕ) :
    weight j x = (1+x)/(((j:ℝ)+1+x)*(j+1+1+x)) := by
  have := hx.1
  unfold weight tail
  push_cast
  field_simp
  ring

theorem positive (hx : x ∈ I) (j : ℕ) : 0 < weight j x := by
  rw [formula hx]
  have := hx.1
  positivity

theorem density (hx : x ∈ I) (j : ℕ) :
    weight j x * gaussWeight x = gaussWeight (branch j x) * |deriv (branch j) x| := by
  have ha := log_two_pos
  have ht := hx.1
  rw [branch,gaussWeight_inverse_jacobian (by simp) hx.1,formula hx,gaussWeight]
  field_simp
  ring

theorem total (hx : x ∈ I) : HasSum (fun j => weight j x) 1 := by
  have hp := gaussWeight_pos hx.1
  convert! (gaussWeight_transfer_hasSum hx.1).div_const (gaussWeight x) using 1
  · funext j
    exact (eq_div_iff hp.ne').mpr (density hx j)
  exact (div_self hp.ne').symm

theorem zero (hx : x ∈ I) : weight 0 x = 1/(2+x) := by
  have := hx.1
  rw [formula hx]
  push_cast
  field_simp
  ring

theorem small (hx : x ∈ I) : weight 0 x ≤ 1/2 := by
  rw [zero hx]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [hx.1])

theorem change (hx : x ∈ I) (hy : y ∈ I) (j : ℕ) :
    tail j y - tail j x = (y-x)*(j:ℝ)/(((j:ℝ)+1+x)*(j+1+y)) := by
  have := hx.1
  have := hy.1
  unfold tail
  field_simp
  ring

theorem moves_right (hx : x ∈ I) (hy : y ∈ I) (h : x ≤ y) (j : ℕ) :
    0 ≤ tail j y-tail j x ∧ tail j y-tail j x ≤ (y-x)/4 := by
  have := hx.1
  have := hy.1
  have he := sub_nonneg.mpr h
  rw [change hx hy]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he
  calc
    (j:ℝ)*4 ≤ (j+1)*(j+1) := by nlinarith [sq_nonneg ((j:ℝ)-1)]
    _ ≤ _ := by gcongr 1 <;> linarith

end
end Tidal.Mixing
