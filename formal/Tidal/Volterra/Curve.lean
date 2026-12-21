import Tidal.Volterra.Primitive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable [CompleteSpace E] {x y : Trajectory E} {z : E}

theorem fundamental (h : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (extend x) (extend y t) t)
    (u : unitInterval) : integral y u = x u-x 0 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.2.1
    (continuous_extend x).continuousOn (f' := extend y)
    (fun t ht => h t ⟨ht.1,ht.2.trans_le u.2.2⟩) ((continuous_extend y).intervalIntegrable _ _)
  rw [extend_eq,show extend x 0 = x 0 from extend_eq x 0] at he
  exact he

theorem origin (h : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (extend x) 0 t)
    (u : unitInterval) : x u = x 0 := by
  have he := fundamental (x := x) (y := 0) (fun t ht => h t ht) u
  rw [map_zero,ContinuousMap.zero_apply] at he
  exact sub_eq_zero.mp he.symm

theorem relation (hx : x 0 = z) :
    x = ContinuousMap.const unitInterval z + integral y ↔
      ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (extend x) (extend y t) t := by
  constructor
  · rintro rfl t ht
    exact (evolves y ht).const_add z
  intro h
  ext t
  rw [ContinuousMap.add_apply,ContinuousMap.const_apply,fundamental h,hx]
  abel

end
end Tidal.Volterra
