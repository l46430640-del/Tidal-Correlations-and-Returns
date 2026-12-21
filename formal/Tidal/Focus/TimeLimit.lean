import Tidal.Focus.Balance

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}
variable {F G : Field} {X : ℝ → V}
variable {s : Strip} {i j : I} {M : ℝ}
variable {U W Z Y : ℝ → V} {e j₀ : ℝ}

theorem total_scale (a : ℝ) (x : V) : total (fixed a*x) = a*total x := by
  rw [show fixed a*x = a • x from rfl,total,map_smul]
  rfl

namespace Strip

def mean (s : Strip) (d : ℝ) (z : ℝ) := (d-s.h (0,z))/s.N (0,z)

theorem Longest.endpoints (h : s.Longest x p) (d : ℝ) :
    s.boundary d x p 1 - s.boundary d x p 0 =
      s.mean d (x 0)*(s.length x (vertical p))^2 := by
  change s.expansion x p d 1 * (s.left x p 1*s.left x p 1)/s.speed x p 1 -
    s.expansion x p d 0 * (s.left x p 0*s.left x p 0)/s.speed x p 0 = _
  rw [left_finish,left_start]
  have hv : vertical p 0 = 1 := by simp [vertical_apply,h.start]
  simp only [speed,mean,expansion,ContinuousMap.sub_apply,ContinuousMap.mul_apply,fixed_apply,
    Field.apply,hv,show ((0:I):ℝ) = 0 from rfl]
  ring

/-- A strictly positive remainder measures the improvement over
three times the inverse initial expansion. -/
theorem Longest.estimate (h : s.Longest x p) {l : Field}
    (hl : ∀ q, s.N.dt q = l q*s.N q) (d : ℝ) :
    s.mean d (x 0)*(s.length x (vertical p))^2 + total (s.saving l d x p) ≤
      3*s.length x (vertical p) := by
  obtain ⟨z,hz,h₀⟩ := h.trial
  have he := (h.balance hl hz d).charge
  rw [h.endpoints,total_sub,total_add,total_scale] at he
  change _ ≤ 3*total (s.speed x p)
  linarith only [he,h₀]

theorem time_limit (hp : s.Period P) {l : Field} (hl : ∀ q, s.N.dt q = l q*s.N q)
    (hr : ∀ t z u v, u^2+v^2 = 1 → 0 < v → 0 < s.remainder l d t z u v)
    (ha : 0 < a) (hm : ∀ z, a ≤ s.mean d z) (ht : s.Trip x u v) :
    s.length x v < 3/a := by
  obtain ⟨y,p,h⟩ := longest hp
  apply (h.dominates _ _ _ ht).trans_lt
  have he := h.estimate hl d
  have hi := total_positive (fun i => (saving_pos hr y p i).le) (saving_pos hr y p 0)
  have hv := s.duration y p
  rw [lt_div_iff₀ ha]
  apply lt_of_mul_lt_mul_right _ hv.le
  nlinarith only [he,hi,mul_le_mul_of_nonneg_right (hm (y 0)) (sq_nonneg (s.length y (vertical p)))]

end Strip

end
end Tidal.Focus
