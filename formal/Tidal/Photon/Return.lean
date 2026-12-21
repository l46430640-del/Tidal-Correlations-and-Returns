import Tidal.Photon.Segments

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {p : Trajectory Background} {X Y : Film} {u : unitInterval}

theorem same_start (h : Travel o l) (hx : Solves p regular field z X)
    (hy : Solves p regular field z Y) : X = Y := by
  have hc := dial_clock h
  have he : EqOn (Volterra.extend p ∘ dial o l) (Volterra.extend p ∘ dial o l) (Ici 0) :=
    Set.eqOn_refl _ _
  have hu := (hx.run hc field_smooth.continuousOn he).unique
    (hy.run hc field_smooth.continuousOn he) ((continuous_extend p).comp_continuousOn hc.regular)
    hc.continuous regular_open field_smooth
  exact hc.dense fun _ ht => hu ht

theorem same_finish (h : Travel o l) (hx : Solves p regular field z X)
    (hy : Solves p regular field w Y) (he : X 1 = Y 1) : z = w := by
  have hc := dial_clock h
  have hh := hy.descend hc field_smooth.continuousOn
  rw [← he] at hh
  have hd : ContinuousOn (reverseTime (dial o l)) (Ici 0) := continuousOn_const.sub hc.regular
  have hf := (hx.descend hc field_smooth.continuousOn).unique hh
    ((continuous_extend _).comp_continuousOn hd) hc.continuous.neg regular_open field_smooth
  have ht : Tendsto (reverseTime (dial o l)) atTop (𝓝 0) := by
    have ht := hc.limit.const_sub 1
    rw [sub_self] at ht
    exact ht
  have hv := tendsto_nhds_unique_of_eventuallyEq
    (((continuous_extend X).tendsto 0).comp ht) (((continuous_extend Y).tendsto 0).comp ht)
    ((eventually_ge_atTop 0).mono fun _ ht => hf ht)
  rw [show Volterra.extend X 0 = X 0 from Volterra.extend_eq _ 0,
    show Volterra.extend Y 0 = Y 0 from Volterra.extend_eq _ 0] at hv
  exact hx.start.symm.trans (hv.trans hy.start)

theorem Segment.recover (L : Segment o c l a u) (h : Travel o l)
    (hx : (a,X) ∈ tracks o c l) (hy : (a,Y) ∈ tracks o c l) (hz : X u ∈ alive a)
    (hr : (L.data 1,X u) ∈ regular) (he : X u = Y u) : X = Y := by
  have hi := invariant h hx u 0 hz
  obtain ⟨U,hu,eu⟩ := L.solves _ hx hi hr
  obtain ⟨V,hv,ev⟩ := L.solves _ hy (invariant h hy u 0 (he ▸ hz)) (he ▸ hr)
  exact unique h hx hy hi (same_finish h hu hv (eu.trans (he.trans ev.symm)))

end
end Tidal.Photon
