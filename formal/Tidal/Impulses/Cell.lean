import Tidal.Periods.Chart
import Tidal.Transport.Residual

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulses
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Scattering Transport Periods
open Pilot (Plane jump Deck)
open scoped Classical ENNReal
variable {s : Model} {r : Reference} {P T x y z ε : ℝ} {μ q : Plane}
  {g : FinalGauge r.o r.offset} {S : Set ℝ}
def slab (P : ℝ) : Measure Plane := volume.restrict (base P)

theorem cylinder_mass (P : ℝ) (hS : MeasurableSet S) :
    slab P {q | q 1 ∈ S} = ENNReal.ofReal P * volume S := by
  rw [slab,Measure.restrict_apply (show MeasurableSet {q : Plane | q 1 ∈ S} from (measurable_pi_apply 1) hS)]
  have he : {q : Plane | q 1 ∈ S} ∩ base P = Periods.pair ⁻¹' (Ioc 0 P ×ˢ S) := by
    ext q
    change q 1 ∈ S ∧ q 0 ∈ Ioc 0 P ∧ q 1 ∈ (univ : Set ℝ) ↔ q 0 ∈ Ioc 0 P ∧ q 1 ∈ S
    rw [iff_true_intro (mem_univ (q 1)),and_true,and_comm]
  have hp : MeasurePreserving Periods.pair volume volume := volume_preserving_finTwoArrow ℝ
  rw [he,hp.measure_preimage (measurableSet_Ioc.prod hS).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc,sub_zero]

theorem finite_law {F : Plane → Plane} (hP : 0 < P) (hd : Deck P F)
    (hp : MeasurePreserving F volume volume) (hS : MeasurableSet S) :
    slab P {q | F q 1 ∈ S} = ENNReal.ofReal P * volume S := by
  let _ : Fact (0 < P) := ⟨hP⟩
  have hc := cylinder P
  have hm : MeasurableSet {q | F q 1 ∈ S} := ((measurable_pi_apply 1).comp hp.measurable) hS
  rw [slab,Measure.restrict_apply hm,← cylinder_mass P hS,slab,
    Measure.restrict_apply (show MeasurableSet {q : Plane | q 1 ∈ S} from (measurable_pi_apply 1) hS)]
  have he := hc.compare (on_plane hd) hp.measurable
    (show MeasurableSet {p : Cylinder P | p.2 ∈ S} from measurable_snd hS)
  exact he.trans (hp.measure_preimage
    (((measurable_pi_apply 1) hS).inter hc.measurable).nullMeasurableSet)

end
end Tidal.Impulses
