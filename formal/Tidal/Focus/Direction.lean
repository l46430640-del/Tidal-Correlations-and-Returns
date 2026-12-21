import Tidal.Focus.Estimates

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}

def vertical (p : V) : V :=
  ⟨fun i => (√(1+(p i)^2))⁻¹,by fun_prop (disch := intros; positivity)⟩
def lateral (p : V) := p*vertical p

@[simp] theorem vertical_apply (p : V) (i : I) : vertical p i = (√(1+(p i)^2))⁻¹ := rfl
@[simp] theorem lateral_apply (p : V) (i : I) : lateral p i = p i * vertical p i := rfl

theorem positive (p : V) (i : I) : 0 < vertical p i := by rw [vertical_apply]; positivity

theorem unit (p : V) (i : I) : (lateral p i)^2 + (vertical p i)^2 = 1 := by
  rw [lateral_apply,vertical_apply,mul_pow,inv_pow,sq_sqrt (by positivity)]
  field_simp
  ring

theorem distance (h : a^2+b^2 ≤ 1) (p : V) (i : I) :
    (lateral p i-a)^2+(vertical p i-b)^2 ≤
      2*vertical p i * (vertical p i - b + p i*(lateral p i-a)) := by
  have hu := unit p i
  rw [lateral_apply] at *
  linarith only [h,hu]

theorem best (h : a^2+b^2 ≤ 1) (p : V) (i : I) :
    0 ≤ vertical p i - b + p i*(lateral p i-a) := by
  have hh := distance h p i
  exact nonneg_of_mul_nonneg_right ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans hh)
    (mul_pos two_pos (positive p i))

theorem unique_best (h : a^2+b^2 ≤ 1) (p : V) (i : I)
    (he : vertical p i - b + p i*(lateral p i-a) = 0) :
    a = lateral p i ∧ b = vertical p i := by
  have hh := distance h p i
  rw [he,mul_zero] at hh
  exact ⟨(sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hh) (sq_nonneg _)))).symm,
    (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hh) (sq_nonneg _)))).symm⟩

theorem Rate.vertical_change (h : Rate p q) :
    Rate (vertical p) (-(lateral p*vertical p*vertical p*q)) := by
  apply rate
  intro i hi
  have hh := (((h.at_time i hi).pow 2).const_add 1)
  have h₁ := hh.sqrt (by simp only [Pi.pow_apply]; positivity)
  apply (h₁.inv (by simp only [Pi.pow_apply]; positivity)).congr_deriv
  simp only [Pi.pow_apply,Volterra.extend_eq]
  simp only [ContinuousMap.neg_apply,ContinuousMap.mul_apply,lateral_apply,vertical_apply]
  field_simp
  ring

theorem Rate.lateral_change (h : Rate p q) :
    Rate (lateral p) (vertical p*vertical p*vertical p*q) := by
  apply (h.mul h.vertical_change).eq
  intro i
  have hu := unit p i
  rw [lateral_apply] at hu
  simp only [ContinuousMap.neg_apply,ContinuousMap.mul_apply,ContinuousMap.add_apply,lateral_apply]
  linear_combination -(vertical p i*q i)*hu

end
end Tidal.Focus
