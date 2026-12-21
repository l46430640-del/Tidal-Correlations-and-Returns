import Tidal.Focus.Adjoint
import Tidal.Focus.Direction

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

theorem bounds (p : V) : Bound (lateral p) 1 ∧ Bound (vertical p) 1 := by
  have h (a b : ℝ) (he : a^2 + b^2 = 1) : |a| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [he,sq_nonneg b,sq_nonneg (a-1),sq_nonneg (a+1)]
  exact ⟨fun i => h _ _ (unit p i),fun i => h _ _ ((add_comm ..).trans (unit p i))⟩

theorem regular (h : Rate p q) (hq : Bound q k) :
    Slope (lateral p) k ∧ Slope (vertical p) k := by
  have ⟨hu,hv⟩ := bounds p
  have h₁ := ((hv.prod hv).prod hv).prod hq
  have h₂ := (((hu.prod hv).prod hv).prod hq).neg
  simp only [one_mul] at h₁ h₂
  exact ⟨h.lateral_change.slope h₁,h.vertical_change.slope h₂⟩

def mix (u v : V) (l : ℝ) := u + l • (v-u)
theorem mix_at (u v : V) (l : ℝ) (i : I) : mix u v l i = (1-l)*u i + l*v i := by
  simp only [mix,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul]
  ring

theorem contract {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (h : Mod r k u) (hy : Slope y k) :
    Mod r k (mix u y l) := by
  intro i j
  rw [mix_at,mix_at,show (1-l)*u i+l*y i-((1-l)*u j+l*y j) =
    (1-l)*(u i-u j)+l*(y i-y j) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hl.2),abs_of_nonneg hl.1]
  have hh := hy.modulus r i j
  linarith only [mul_le_mul_of_nonneg_left (h i j) (sub_nonneg.mpr hl.2),
    mul_le_mul_of_nonneg_left hh hl.1]

theorem allowed {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (h : a^2+b^2 ≤ 1) (he : c^2+d^2 = 1) :
    ((1-l)*a+l*c)^2+((1-l)*b+l*d)^2 ≤ 1 := by
  have h₀ := mul_nonneg (sub_nonneg.mpr hl.2) hl.1
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hl.2),
    congrArg (l*·) he,mul_nonneg h₀ (add_nonneg (sq_nonneg (a-c)) (sq_nonneg (b-d)))]

end
end Tidal.Focus
