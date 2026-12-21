import Tidal.Critical.Bound

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Critical
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {V M N : Mat} {t z : ℂ} {s r : ℝ}

open Cost
variable (h : Ray M V t)
include h

theorem Ray.admissible : Tide M := by
  rw [← original h.starts]
  exact valid h.tide _

theorem Ray.trial (hr : r ∈ Ico (0:ℝ) 1) :
    Tide (along V t (1-r)) ∧ weight (M-along V t (1-r)) = r*clearance M := by
  obtain ⟨hu,hv,_⟩ := h.path (1-r) ⟨sub_pos.mpr hr.2,sub_le_self _ hr.1⟩
  exact ⟨hu,by rwa [sub_sub_cancel] at hv⟩

theorem Ray.maximum (hr : r ∈ Ico (0:ℝ) 1) (D : Guard.Reports) :
    ∃ N, D.Worst M N r := by
  let _ := FiniteDimensional.proper ℝ Mat
  let U := closedBall M (r*clearance M) ∩ D.allowed
  have hu (N : Mat) : N ∈ U ↔ weight (M-N) ≤ r*clearance M ∧ N ∈ D.allowed := by
    rw [Precision.frobenius,← dist_eq_norm,dist_comm]
    exact Iff.rfl
  have ht (j : ℕ) : Continuous (fun N : Mat => Matrix.trace (N^j)) :=
    (continuous_id.pow j).matrix_trace
  have hc : ContinuousOn (fun N => ‖special N-special M‖) U := by
    intro N hN
    have hv : ContinuousAt special N :=
      (continuousAt_const.mul ((ht 3).continuousAt.pow 2)).div
        ((ht 2).continuousAt.pow 3) (pow_ne_zero _ (h.safe hr ((hu _).mp hN).1))
    exact (hv.sub continuousAt_const).norm.continuousWithinAt
  obtain ⟨hp,hd⟩ := h.trial hr
  have hh : IsCompact U := (isCompact_closedBall ..).inter_right D.closed
  obtain ⟨N,hN,hn⟩ := hh.exists_isMaxOn ⟨_,(hu _).mpr ⟨hd.le,D.tides _ hp⟩⟩ hc
  obtain ⟨hx,ha⟩ := (hu N).mp hN
  exact ⟨N,ha,hx,h.safe hr hx,fun _ hv he => hn ((hu _).mpr ⟨he,hv⟩)⟩

end
end Tidal.Critical
