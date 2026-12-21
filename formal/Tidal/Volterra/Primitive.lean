import Tidal.Volterra.Superpose
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff Classical
variable {E F : Type} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Trajectory (E : Type) [TopologicalSpace E] := C(unitInterval,E)


def extend (x : Trajectory E) := IccExtend zero_le_one x

theorem continuous_extend (x : Trajectory E) : Continuous (extend x) :=
  continuous_IccExtend_iff.mpr x.continuous

theorem extend_eq (x : Trajectory E) (s : unitInterval) : extend x s = x s :=
  IccExtend_val zero_le_one x s

variable [NormedSpace ℝ E] [CompleteSpace E]

def sweep (x : Trajectory E) (t : ℝ) := ∫ s in (0:ℝ)..t, extend x s

theorem derivative (x : Trajectory E) (t : ℝ) : HasDerivAt (sweep x) (extend x t) t :=
  let h := continuous_extend x
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

omit [CompleteSpace E] in
theorem sweep_bound (x : Trajectory E) (t : unitInterval) : ‖sweep x t‖ ≤ ‖x‖ := by
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s _ => (x.norm_coe_le_norm (projIcc _ _ zero_le_one s))))
  rw [sub_zero,abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_right (norm_nonneg x) t.2.2

def integral : Trajectory E →L[ℝ] Trajectory E :=
  LinearMap.mkContinuous
    { toFun := fun x : Trajectory E =>
        ⟨fun t => sweep x t,(continuous_iff_continuousAt.mpr fun t =>
          (derivative x t).continuousAt).comp continuous_subtype_val⟩
      map_add' := fun x y => by
        ext t
        exact intervalIntegral.integral_add ((continuous_extend x).intervalIntegrable _ _)
          ((continuous_extend y).intervalIntegrable _ _)
      map_smul' := fun c x => by
        ext t
        exact intervalIntegral.integral_smul c (extend x) }
    1 (by
      intro x
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr (sweep_bound x))

theorem integral_apply (x : Trajectory E) (t : unitInterval) :
    integral x t = sweep x t := rfl

theorem starts (x : Trajectory E) : integral x 0 = 0 := by
  change sweep x 0 = _
  simp [sweep]

theorem evolves (x : Trajectory E) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (extend (integral x)) (extend x t) t := by
  apply (derivative x t).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact extend_eq (integral x) ⟨s,Ioo_subset_Icc_self hs⟩

end
end Tidal.Volterra
