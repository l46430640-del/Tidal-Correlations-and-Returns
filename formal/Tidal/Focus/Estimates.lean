import Tidal.Focus.Compact
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}

def Slope (x : V) (k : ℝ) := ∀ i j, |x i - x j| ≤ k*|(i:ℝ)-j|
def Bound (x : V) (k : ℝ) := ∀ i, |x i| ≤ k

theorem Rate.slope (h : Rate x y) (hy : Bound y k) : Slope x k := by
  have hh (i j : I) (he : (j:ℝ) < i) : |x i - x j| ≤ k*|(i:ℝ)-j| := by
    obtain ⟨m,hm,ha⟩ := exists_hasDerivAt_eq_slope (extend x) (extend y) he
      (continuous_extend x).continuousOn (fun m hm => h m ⟨j.2.1.trans_lt hm.1,hm.2.trans_le i.2.2⟩)
    rw [Volterra.extend_eq,Volterra.extend_eq,eq_div_iff (sub_pos.mpr he).ne'] at ha
    rw [← ha,abs_mul]
    exact mul_le_mul_of_nonneg_right (hy _) (abs_nonneg _)
  intro i j
  rcases lt_trichotomy (j:ℝ) i with he|he|he
  · exact hh i j he
  · simp [show j = i from Subtype.ext he]
  rw [abs_sub_comm,abs_sub_comm (i:ℝ)]
  exact hh j i he

theorem Slope.modulus (h : Slope x k) (r : V) : Mod r k x :=
  fun i j => (h i j).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem Slope.bound (h : Slope x k) (hk : 0 ≤ k) (hx : |x 0| ≤ b) : Bound x (b+k) := by
  intro t
  have hh := h t 0
  simp only [show ((0:I):ℝ) = 0 from rfl,sub_zero,abs_of_nonneg t.2.1] at hh
  linarith only [abs_sub_abs_le_abs_sub (x t) (x 0),hx,hh,mul_le_of_le_one_right hk t.2.2]

theorem total_positive (h : ∀ i, 0 ≤ x i) {i : I} (hi : 0 < x i) : 0 < total x := by
  apply intervalIntegral.integral_pos zero_lt_one (continuous_extend x).continuousOn
    (fun t _ => h _)
  exact ⟨i,i.2,by rw [Volterra.extend_eq]; exact hi⟩

theorem total_zero (h : ∀ i, 0 ≤ x i) (hv : total x ≤ 0) (i : I) : x i = 0 :=
  (h i).eq_or_lt.resolve_right (fun hi => hv.not_gt (total_positive h hi)) |>.symm

theorem total_cont : Continuous total :=
  (ContinuousMap.evalCLM ℝ (1:I) : V →L[ℝ] ℝ).continuous.comp integral.continuous

theorem total_rate {X : ℝ → V} (h : HasDerivAt X y t) :
    HasDerivAt (fun s => total (X s)) (total y) t :=
  (ContinuousMap.evalCLM ℝ (1:I) : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _
    ((Volterra.integral (E := ℝ)).hasFDerivAt.comp_hasDerivAt t h)

end
end Tidal.Focus
