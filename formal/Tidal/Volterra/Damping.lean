import Tidal.Volterra.Primitive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


def scale (k : ℝ) : Trajectory E →L[ℝ] Trajectory E :=
  operator ⟨fun t => exp (k*t) • ContinuousLinearMap.id ℝ E,by fun_prop⟩

theorem scale_apply (k : ℝ) (x : Trajectory E) (t : unitInterval) :
    scale k x t = exp (k*t) • x t := rfl

theorem undo (k : ℝ) :
    (scale k * scale (-k) : Trajectory E →L[ℝ] Trajectory E) = 1 := by
  ext x t
  change exp (k*t) • exp (-k*t) • x t = x t
  rw [smul_smul,← exp_add,neg_mul,add_neg_cancel,exp_zero,one_smul]

theorem redo (k : ℝ) :
    (scale (-k) * scale k : Trajectory E →L[ℝ] Trajectory E) = 1 := by
  simpa only [neg_neg] using undo (E := E) (-k)

variable [CompleteSpace E] {k : ℝ}

theorem cost (A : Trajectory (E →L[ℝ] E)) (hk : 0 < k) (x : Trajectory E)
    (t : unitInterval) :
    ‖integral (operator A (scale k x)) t‖ ≤
      ‖A‖ * ‖x‖ * (k⁻¹ * exp (k*t)) := by
  have hi : ∀ s ∈ Ioc (0:ℝ) t,
      ‖extend (operator A (scale k x)) s‖ ≤ ‖A‖*‖x‖*exp (k*s) := by
    intro s hs
    let u : unitInterval := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
    change ‖extend _ u‖ ≤ _
    rw [extend_eq,operator_apply,scale_apply,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    rw [mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_right
      (((A u).le_opNorm (x u)).trans (mul_le_mul (A.norm_coe_le_norm u)
        (x.norm_coe_le_norm u) (norm_nonneg (x u)) (norm_nonneg A))) (exp_pos _).le
  have hc : Continuous (fun s : ℝ => ‖A‖*‖x‖*exp (k*s)) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le t.2.1
    (.of_forall hi) (hc.intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left exp hk.ne',
    integral_exp,smul_eq_mul]
  gcongr
  exact sub_le_self _ (exp_pos _).le

def damped (A : Trajectory (E →L[ℝ] E)) (k : ℝ) : Trajectory E →L[ℝ] Trajectory E :=
  scale (-k) * (integral * operator A) * scale k

theorem gain (A : Trajectory (E →L[ℝ] E)) (hk : 0 < k) :
    ‖damped A k‖ ≤ ‖A‖/k := by
  refine (damped A k).opNorm_le_bound (div_nonneg (norm_nonneg A) hk.le) fun x => ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg (div_nonneg (norm_nonneg A) hk.le)
    (norm_nonneg x))).mpr fun t => ?_
  change ‖scale (-k) (integral (operator A (scale k x))) t‖ ≤ _
  rw [scale_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),neg_mul,exp_neg]
  exact (mul_le_mul_of_nonneg_left (cost A hk x t) (by positivity)).trans_eq (by
    have := exp_pos (k*t)
    field_simp)

end
end Tidal.Volterra
