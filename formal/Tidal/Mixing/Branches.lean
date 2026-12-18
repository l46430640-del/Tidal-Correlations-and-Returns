import Tidal.Mixing.Kernel

open Set Filter Topology Real
namespace Tidal.Mixing
noncomputable section
open BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! Except at the first two digits all reverse weights increase.
The second inverse branch is within 1/2 of every other branch,
so its value is a useful centering constant. -/

variable {x y : ℝ} {j : ℕ}

theorem first_loss (hx : x ∈ I) (hy : y ∈ I) (h : x ≤ y) :
    0 ≤ weight 0 x-weight 0 y ∧ weight 0 x-weight 0 y ≤ (y-x)/4 := by
  have hz (z : ℝ) (hz : z ∈ I) : tail 0 z = 1 := by
    simp [tail,show 1+z ≠ 0 by linarith [hz.1]]
  rw [weight,weight,hz x hx,hz y hy,show (1-tail 1 x)-(1-tail 1 y) = tail 1 y-tail 1 x by ring]
  exact moves_right hx hy h 1

theorem first_two (hx : x ∈ I) (hy : y ∈ I) (h : x ≤ y) :
    weight 0 x-weight 0 y + (weight 1 x-weight 1 y) ≤ (y-x)/4 := by
  have hz (z : ℝ) (hz : z ∈ I) : tail 0 z = 1 := by
    simp [tail,show 1+z ≠ 0 by linarith [hz.1]]
  simp only [weight,hz x hx,hz y hy]
  linarith only [(moves_right hx hy h 2).2]

theorem gain (hx : x ∈ I) (hy : y ∈ I) (h : x ≤ y) (hj : 2 ≤ j) :
    weight j x ≤ weight j y := by
  have ht : (2:ℝ) ≤ j := by exact_mod_cast hj
  have ha := hx.1
  have hb := hy.1
  have hm : (1+x)*(1+y) ≤ (j:ℝ)*(j+1) := by
    have : (1+x)*(1+y) ≤ 2*2 := by gcongr <;> linarith [hx.2,hy.2]
    nlinarith
  unfold weight
  suffices tail (j+1) y - tail (j+1) x ≤ tail j y-tail j x by linarith
  rw [change hx hy,change hx hy]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,mul_assoc (y-x)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
  linarith only [hm]

theorem travel (hx : x ∈ I) (hy : y ∈ I) (h : x ≤ y) (j : ℕ) :
    |branch j x-branch j y| ≤ if j = 0 then y-x else (y-x)/4 := by
  have := hx.1
  have := hy.1
  have hh := sub_nonneg.mpr h
  unfold branch gaussInv
  rw [show 1/((j:ℝ)+1+x)-1/(j+1+y) = (y-x)/((j+1+x)*(j+1+y)) by
    field_simp; ring, abs_of_nonneg (by positivity)]
  split
  · apply div_le_self hh
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  next he =>
    have : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    exact div_le_div_of_nonneg_left hh (by norm_num) (by nlinarith)

theorem center (hy : y ∈ I) (j : ℕ) : |branch j y-branch 1 y| ≤ 1/2 := by
  have hp := hy.1
  have ht : branch 1 y ≤ 1/2 := by
    simp only [branch,gaussInv,Nat.cast_one]
    exact one_div_le_one_div_of_le two_pos (by linarith)
  rw [abs_le]
  refine ⟨by linarith [(branch_mem hy j).1],?_⟩
  simp only [branch,gaussInv,Nat.cast_one]
  have hb : 1/((j:ℝ)+1+y) ≤ 1/(1+y) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  refine (sub_le_sub hb le_rfl).trans ?_
  field_simp
  nlinarith

end
end Tidal.Mixing
