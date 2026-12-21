import Tidal.Volterra.Clock
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Volterra
open scoped Classical ContDiff
variable {E : Type} [NormedAddCommGroup E]

theorem closed_all {ι A : Type} [TopologicalSpace A] {Q : A → ι → Prop}
    (h : ∀ i, IsClosed {x | Q x i}) : IsClosed {x | ∀ i, Q x i} := by
  simp only [ofPred_forall]
  exact isClosed_iInter h

/-- Compactness in the uniform norm on the closed optical time interval. -/
theorem ascoli [ProperSpace E] (B : ℝ) (K : ℝ≥0) :
    IsCompact {X : Trajectory E | (∀ u, ‖X u‖ ≤ B) ∧ LipschitzWith K X} := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_
    (LipschitzWith.uniformEquicontinuous _ K (fun X => X.2.2)).equicontinuous
  have he : ContinuousMap.toFun '' {X : Trajectory E | (∀ u, ‖X u‖ ≤ B) ∧ LipschitzWith K X} =
      {x : unitInterval → E | (∀ u, ‖x u‖ ≤ B) ∧ ∀ u v, dist (x u) (x v) ≤ K * dist u v} := by
    ext x
    constructor
    · rintro ⟨X,⟨h,h'⟩,rfl⟩
      exact ⟨h,h'.dist_le_mul⟩
    rintro ⟨h,h'⟩
    have hl := LipschitzWith.of_dist_le_mul h'
    exact ⟨⟨x,hl.continuous⟩,⟨h,hl⟩,rfl⟩
  rw [he]
  apply (isCompact_pi_infinite (fun _ => isCompact_closedBall (0:E) B)).of_isClosed_subset
  · exact (closed_all (fun u => isClosed_le (by fun_prop) continuous_const)).inter
      (closed_all fun u => closed_all fun v =>
        isClosed_le (by fun_prop) continuous_const)
  exact fun x hx u => by simpa [mem_closedBall] using hx.1 u

end
end Tidal.Photon
