import Tidal.Grid.Cylinder

open Set Filter Topology Real MeasureTheory
namespace Tidal.Grid
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

/-- Under the invariant law the cost of a display boundary is at
most twice its length in the unit interval, at any fixed round. -/
theorem boundary {A u : ℝ} (ha : 0 < A) (hu : 0 ≤ u) (a : ℕ) :
    gaussMeasure (gaussMap^[a] ⁻¹' edge A u) ≤
      ENNReal.ofReal (2*((2*A*(1+u)+2)*(2*u))) := by
  have hm : MeasurableSet (edge A u) := by
    simp only [edge,ofPred_exists]
    exact MeasurableSet.iUnion fun j => (isClosed_le
      (by fun_prop) continuous_const).measurableSet
  have hb : phase (edge A u) ≤ ENNReal.ofReal ((2*A*(1+u)+2)*(2*u)) := by
    rw [phase,Measure.restrict_apply hm]
    apply le_trans _ (fringe ha zero_le_one hu 0)
    refine measure_mono fun x h => ⟨?_,h.1⟩
    exact ⟨by linarith [h.2.1],by linarith [h.2.2]⟩
  rw [(measurePreserving_gaussMap.iterate _).measure_preimage hm.nullMeasurableSet]
  refine (equivalent.2 _).trans ?_
  rw [Measure.smul_apply,smul_eq_mul]
  rw [ENNReal.ofReal_mul two_pos.le,ENNReal.ofReal_ofNat]
  exact mul_le_mul_right hb _

end
end Tidal.Grid
