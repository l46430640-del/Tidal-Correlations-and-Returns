import Tidal.Return.Zeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

/-! The fraction of kinetic energy up to the first minimum of the
running average of cos². The radial equations never fall below it
on an interval starting at a zero of s. -/

def root (x : ℝ) := √(1-x^2)
def balance (q : ℝ) := (1-2*q^2)*arccos (-q) - q*root q

structure Critical (q : ℝ) : Prop where
  pos : 0 < q
  small : q < 1
  equ : (1-2*q^2)*arccos (-q) = q*root q

theorem root_pos (h : x ∈ Ioo (-1:ℝ) 1) : 0 < root x :=
  sqrt_pos.mpr (by linarith only [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)])

theorem root_sq (h : x ∈ Ioo (-1:ℝ) 1) : root x^2 = 1-x^2 :=
  sq_sqrt (sqrt_pos.mp (root_pos h)).le

theorem Critical.loc (h : Critical q) : q ∈ Ioo (-1:ℝ) 1 :=
  ⟨neg_one_lt_zero.trans h.pos,h.small⟩

theorem Critical.neg (h : Critical q) : -q ∈ Ioo (-1:ℝ) 1 :=
  ⟨neg_lt_neg h.small,by linarith only [h.pos]⟩

theorem Critical.gap (h : Critical q) : 0 < 1-2*q^2 := by
  exact pos_of_mul_pos_left (h.equ.symm ▸ mul_pos h.pos (root_pos h.loc)) (arccos_nonneg _)

theorem start (hy : y = √(3/8)) : 0 < balance y := by
  have h : y^2 = 3/8 := hy ▸ sq_sqrt (by norm_num)
  have hp : 0 < y := hy ▸ by positivity
  have hx : 1/2 < y := by nlinarith
  have hy₁ : y < 1 := by nlinarith
  have he := root_sq (x := y) ⟨by linarith,hy₁⟩
  have ht : arccos y ≤ π/3 := by
    rw [← arccos_cos (x := π/3) (by positivity) (by linarith [pi_pos]),cos_pi_div_three]
    exact antitone_arccos hx.le
  rw [balance,arccos_neg,h]
  linarith only [ht,pi_gt_three,he,h,sq_nonneg (y-root y)]

theorem critical : ∃ q, Critical q ∧ 3/8 < q^2 := by
  let a := √(3/8)
  have h : a^2 = 3/8 := sq_sqrt (by norm_num)
  have hp : 0 < a := by unfold a; positivity
  have h₀ : 0 < balance a := start rfl
  have h₁ : balance 1 < 0 := by simp [balance,root]; linarith only [pi_pos]
  have hc : Continuous balance := by unfold balance root; fun_prop
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc' (show a ≤ 1 by nlinarith)
    hc.continuousOn (show (0:ℝ) ∈ Icc (balance 1) (balance a) from ⟨h₁.le,h₀.le⟩)
  have hq₀ : a < q := hq.1.lt_of_ne (by rintro rfl; exact h₀.ne' he)
  have hq₁ : q < 1 := hq.2.lt_of_ne (by rintro rfl; exact h₁.ne he)
  exact ⟨q,⟨hp.trans hq₀,hq₁,sub_eq_zero.mp he⟩,by nlinarith⟩

end
end Tidal.Kinetic
