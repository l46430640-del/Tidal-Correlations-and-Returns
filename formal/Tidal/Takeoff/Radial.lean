import Tidal.Takeoff.Face

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Takeoff
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff ENat
variable {ν r g θ σ : ℝ} {f : Point → ℝ} {z : Point} {k m : ℕ}
variable {A n : ℝ}

def radial (ν A n : ℝ) (z : Point) : Profile
  | .f => fun x => -A/4 + row ν z height x
  | .n => fun _ => n
  | .w => row ν z speed
  | .M => row ν z (first ν)
  | .F => fun x => n * row ν z second x

def weight (n : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => n
  | k+2 => weight n k

theorem weights (n : ℝ) (k : ℕ) : weight n k * weight n (k+1) = n := by
  induction k with
  | zero => simp [weight]
  | succ k ih => rw [weight.eq_3,mul_comm,ih]

theorem weight_ne (hn : n ≠ 0) (k : ℕ) : weight n k ≠ 0 :=
  left_ne_zero_of_mul ((weights n k).symm ▸ hn : weight n k * weight n (k+1) ≠ 0)

theorem radial_smooth (h : cap z + back z ≠ 0) (ν A n : ℝ) (j : Realize.Field) :
    ContDiffAt ℝ ∞ (radial ν A n z j) 0 := by
  obtain ⟨hf,hw,hM,hF⟩ := fields_smooth h ν
  cases j with
  | f => exact contDiffAt_const.add (row_smooth hf _)
  | n => exact contDiffAt_const
  | w => exact row_smooth hw _
  | M => exact row_smooth hM _
  | F => exact contDiffAt_const.mul (row_smooth hF _)

theorem normalized (hn : n ≠ 0) (ν A : ℝ) (z : Point) (k : ℕ) :
    slope (radial ν A n z) k = fun x => weight n k * row ν z (family ν k) x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [slope,family,weight,radial]
  | one => rfl
  | more k h₀ h₁ =>
    have he : factor (radial ν A n z) k / slope (radial ν A n z) (k+1) =
        fun x => weight n k *
          row ν z (fun y => 2*(speed y - k) / family ν (k+1) y) x := by
      rw [h₁]
      funext x
      rw [Pi.div_apply]
      unfold factor row
      simp only [radial,row]
      conv_rhs => rw [← mul_div_assoc,← mul_div_mul_left _ _ (weight_ne hn (k+1))]
      congr 1
      linear_combination -2 * (speed (shift ν z x) - k) * weights n k
    rw [slope,he,deriv_const_mul_field',deriv_row,h₀,weight,family]
    funext x
    simp only [Pi.add_apply,row,mul_add]

end
end Tidal.Takeoff
