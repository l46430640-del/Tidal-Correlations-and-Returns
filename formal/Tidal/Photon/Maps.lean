import Tidal.Photon.Causal

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable (h : Travel o l) {u : unitInterval}

/-- Use the identity as a measurable extension across the excluded zero
section. All differential assertions will be on the open domain. -/
def evolve (h : Travel o l) (c : ℝ) (u : unitInterval) (a : ℝ) (z : Space) : Space :=
  if z ∈ alive a then send h c u a z else z

theorem live (c : ℝ) (u : unitInterval) (hz : z ∈ alive a) :
    evolve h c u a z = send h c u a z := if_pos hz

theorem live_iff (c : ℝ) (u : unitInterval) (a : ℝ) (z : Space) :
    evolve h c u a z ∈ alive a ↔ z ∈ alive a := by
  unfold evolve
  split
  · rename_i hz
    exact iff_of_true (received h c u hz) hz
  exact Iff.rfl

theorem varying (c : ℝ) (u : unitInterval) (hz : z ∈ alive a) :
    ContinuousAt (fun p : ℝ × Space => evolve h c u p.1 p.2) (a,z) := by
  have hv : ContinuousAt (fun p : ℝ × Space => send h c u p.1 p.2) (a,z) :=
    (joint h c hz).eval continuousAt_const
  exact hv.congr (eventuallyEq_of_mem (open_domain.mem_nhds hz)
    fun _ hw => (live h c u hw).symm)

theorem evolves (c : ℝ) (u : unitInterval) (hz : z ∈ alive a) :
    ContinuousAt (evolve h c u a) z :=
  (varying h c u hz).comp (x := z) (f := fun y => (a,y)) (by fun_prop)

theorem measurable (c : ℝ) (u : unitInterval) (a : ℝ) :
    Measurable (evolve h c u a) := by
  have hc : ContinuousOn (send h c u a) (alive a) := by
    refine (show ContinuousOn (evolve h c u a) (alive a) from fun z hz =>
      (evolves h c u hz).continuousWithinAt).congr ?_
    exact fun _ hz => (live h c u hz).symm
  exact hc.measurable_piecewise continuous_id.continuousOn (open_alive a).measurableSet

theorem projection (c : ℝ) (u : unitInterval) (a : ℝ) (z : Space) :
    (evolve h c u a z).1.1 = z.1.1 := by
  unfold evolve
  split
  · unfold send
    rw [all_momenta h (propagates h c a z) u 0,initial]
  rfl

theorem positive_input (ha : a ≠ 0) (c : ℝ) (y : Space) :
    ∀ t ≥ 0, atDial o l (propagate h c a (scale |a| y)) t = scale |a| (Optical.phase o c y t) := by
  obtain ⟨X,hx,he⟩ := represent h ha c y
  rw [← determined h c (subset_closure hx) (.inl ha) (launch h he)]
  exact he

theorem positive_time (ha : a ≠ 0) (c : ℝ) (ht : 0 ≤ t) (hu : dial o l t = u)
    (z : Space) :
    evolve h c u a (scale |a| z) = scale |a| (Optical.phase o c z t) := by
  have he := positive_input h ha c z
  have hh := he t ht
  rw [atDial,Function.comp_apply,hu,Volterra.extend_eq] at hh
  exact (live h c u (.inl ha)).trans hh

theorem positive_end (ha : a ≠ 0) (g : FinalGauge o c) (z : Space) :
    evolve h c 1 a (scale |a| z) = scale |a| (land g z) := by
  have he := positive_input h ha c z
  exact (live h c 1 (.inl ha)).trans (landing h g he)

end
end Tidal.Photon
