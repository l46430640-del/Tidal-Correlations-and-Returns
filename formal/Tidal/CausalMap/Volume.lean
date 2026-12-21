import Tidal.CausalMap.Deck
import Tidal.Photon.Volume
import Tidal.Transport.Area

open Set Filter Topology Metric MeasureTheory
namespace Tidal.CausalMap
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica
open Pilot (Plane jump Deck)
open Liouville Transport
open Scattering (Space FinalGauge exists_gauge)
open Volterra (Exact Through Trajectory)
open Optical (Travel)
open Photon (alive)
open scoped Classical ContDiff
variable {s : Model} {r : Reference} {a b l t T : ℝ} {u : unitInterval}
  {g : FinalGauge r.o r.offset} {μ q : Plane} {z w : Space}

variable (s r) (hw : Travel r.o l) (u : unitInterval) (a : ℝ)

theorem measurable :
    Measurable (forward s r hw u a) :=
  (smooth_decode s r).continuous.measurable.comp
    ((Photon.measurable hw r.offset u a).comp (smooth_encode s r).continuous.measurable)

theorem area (μ : Plane) :
    MeasurePreserving (slice (forward s r hw u a) μ) volume volume := by
  have he := conjugate_area (Photon.area hw r.offset u a (push r μ)) s r μ
  convert! he using 1
  funext q
  unfold slice forward conjugate
  simp only [Function.comp_apply,decode,Photon.projection,Photon.sheet_value,encode,launch,pull_push]

theorem preserves (h : Radial s r) :
    MeasurePreserving (forward s r hw u a) volume volume :=
  Photon.assemble (measurable s r hw u a) (conserved s r hw u a)
    (shape (deck h hw u a)) (area s r hw u a)

theorem punctured (h : Radial s r) :
    MeasurePreserving (forward s r hw u a)
      (volume.restrict (alive a)) (volume.restrict (alive a)) := by
  have he := preserves s r hw u a h
  have hk : forward s r hw u a ⁻¹' alive a = alive a := ext fun _ => live s r hw u a _
  refine ⟨he.measurable,Measure.ext fun S hs => ?_⟩
  rw [Measure.map_apply he.measurable hs,Measure.restrict_apply (he.measurable hs),
    Measure.restrict_apply hs,← hk,← preimage_inter,
    he.measure_preimage (hs.inter (Photon.open_alive a).measurableSet).nullMeasurableSet,hk]

end
end Tidal.CausalMap
