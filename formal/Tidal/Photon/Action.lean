import Tidal.Photon.Return
import Tidal.Photon.Schedule
import Tidal.Optical.Density

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {u : unitInterval}

theorem Segment.solution (L : Segment o c l a u) (h : Travel o l) (hz : z ∈ alive a)
    (hr : (L.data 1,evolve h c u a z) ∈ regular) :
    ∃ X, Solves L.data regular field z X ∧ X 1 = evolve h c u a z := by
  rw [live h c u hz] at hr ⊢
  have hh := L.solves _ (propagates h c a z) (by rwa [initial]) hr
  rw [initial] at hh
  exact hh

theorem Segment.no_cost (L : Segment o c l 0 u) {X : Film}
    (h : Solves L.data regular field z X) :
    transform L.data (action form energy field) X = 0 := by
  ext v
  rw [transform_apply Optical.canonical.cost_smooth.continuousOn h.1,
    Optical.density (show (L.data v,X v) ∈ regular from h.1 v)]
  simp [L.null rfl]

theorem Segment.exact (L : Segment o c l 0 u) (h : Travel o l) (hz : z ∈ alive 0)
    (hr : (L.data 1,evolve h c u 0 z) ∈ regular) :
    Exact form (evolve h c u 0) (fun _ => 0) z := by
  obtain ⟨X,hx,_⟩ := L.solution h hz hr
  obtain ⟨S,_,hs⟩ := family regular_open field_smooth hx
  refine (hs.exact_flow Optical.canonical 1).congr ?_ ?_
  · have hc : ContinuousAt (fun w => (L.data 1,evolve h c u 0 w)) z :=
      continuousAt_const.prodMk_nhds (evolves h c u hz)
    filter_upwards [hs.nearby,(open_alive 0).mem_nhds hz,hc (regular_open.mem_nhds hr)]
      with w hw hv hr'
    obtain ⟨Y,hy,he⟩ := L.solution h hv hr'
    exact he.symm.trans (congrArg (fun Z : Film => Z 1) (same_start h hy hw))
  filter_upwards [hs.nearby] with y hy
  change (0:ℝ) = Volterra.integral (transform L.data (action form energy field) (S y)) 1
  rw [L.no_cost hy,map_zero]
  rfl

theorem one_form {F : Space → Space} (hf : Exact form F (fun _ => 0) z) (v : Space) :
    form (F z) (fderiv ℝ F z v) = form z v := by
  have hh := hf.primitive v
  rw [(hasFDerivAt_const _ _).fderiv,zero_apply] at hh
  exact (sub_eq_zero.mp hh.symm).symm

end
end Tidal.Photon
