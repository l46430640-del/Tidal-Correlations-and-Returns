import Tidal.Ranging.Gain

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

open Letter.Tilt Spectral

def weight (σ : ℂ) := min 1 √(2*‖σ‖)

theorem weight_bounds (σ : ℂ) : 0 ≤ weight σ ∧ weight σ ≤ 1 :=
  ⟨le_min zero_le_one (sqrt_nonneg _),min_le_left ..⟩

theorem weight_eq {σ : ℂ} (h : 1/2 ≤ ‖σ‖) : weight σ = 1 := by
  exact min_eq_left (Real.one_le_sqrt.mpr (by linarith))

/-- The weight equals one on the original measurement range and
removes the square root divergence at a vanishing index. -/
theorem root_bound (σ : ℂ) : weight σ*|spread σ| ≤ 7 := by
  by_cases hs : σ = 0
  · simp [hs,weight]
  have hn := norm_pos_iff.mpr hs
  let r := √(27/(4*‖σ‖))
  have hp : 0 ≤ r := sqrt_nonneg _
  have he : weight σ*r ≤ 4 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right ..) hp).trans ?_
    unfold r
    rw [← sqrt_mul (by positivity),sqrt_le_iff]
    refine ⟨by norm_num,?_⟩
    rw [show 2*‖σ‖*(27/(4*‖σ‖)) = 27/2 by field_simp; norm_num]
    norm_num
  have hh : |spread σ| ≤ 3+r := by
    have ht := abs_sub_le (spread σ) r 0
    rw [sub_zero,sub_zero,abs_of_nonneg hp] at ht
    exact ht.trans (add_le_add_left (conditioning hs) _)
  exact (mul_le_mul_of_nonneg_left hh (weight_bounds σ).1).trans
    (by linarith only [he,(weight_bounds σ).2])

end
end Tidal.Ranging
