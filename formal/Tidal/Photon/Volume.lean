import Tidal.Photon.Area

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

theorem assemble {F : Space → Space} (hm : Measurable F)
    (hp : ∀ z, (F z).1.1 = z.1.1) (ht : Shape F)
    (hv : ∀ μ, MeasurePreserving (fun q => (F ((μ,q),0)).1.2) volume volume) :
    MeasurePreserving F volume volume := by
  let B := fun x : Launch => (F (x,0)).2
  let f := fun x : Launch => (x.1,(F (x,0)).1.2)
  have hc := hm.comp (show Measurable (fun x : Launch => (x,(0:Plane))) by fun_prop)
  have hj : MeasurePreserving f volume volume :=
    (MeasurePreserving.id (volume : Measure Plane)).skew_product
      (g := fun μ q => (F ((μ,q),0)).1.2) hc.fst.snd (.of_forall fun m => (hv m).map_eq)
  have hs := (MeasurePreserving.id (volume : Measure Launch)).skew_product
    (g := fun x p => p + B x)
    (measurable_snd.add (hc.snd.comp measurable_fst))
    (.of_forall fun x => (measurePreserving_add_right volume (B x)).map_eq)
  convert! (hj.prod (MeasurePreserving.id (volume : Measure Plane))).comp hs using 1
  apply funext; intro z
  have he := congrArg Prod.snd (ht z).1
  exact Prod.ext (Prod.ext (hp z) he) (ht z).2

variable (h : Travel o l)

/-- Liouville volume for every optical time, including the massless
endpoint. The zero section has been fixed by convention. -/
theorem preserves (c : ℝ) (u : unitInterval) (a : ℝ) :
    MeasurePreserving (evolve h c u a) volume volume :=
  assemble (measurable h c u a) (projection h c u a) (triangular h c u a) (area h c u a)

theorem punctured (c : ℝ) (u : unitInterval) (a : ℝ) :
    MeasurePreserving (evolve h c u a) (volume.restrict (alive a)) (volume.restrict (alive a)) := by
  have he := preserves h c u a
  have hk : evolve h c u a ⁻¹' alive a = alive a := ext fun _ => live_iff h c u a _
  refine ⟨he.measurable,Measure.ext fun S hs => ?_⟩
  rw [Measure.map_apply he.measurable hs,Measure.restrict_apply (he.measurable hs),
    Measure.restrict_apply hs,← hk,← preimage_inter,
    he.measure_preimage (hs.inter (open_alive a).measurableSet).nullMeasurableSet,hk]

end
end Tidal.Photon
