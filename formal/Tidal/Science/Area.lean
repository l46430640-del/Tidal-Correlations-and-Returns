import Tidal.Science.Noise
import Tidal.Cost.Robust

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Instant Particle
variable {g : Weaver.Metric} {A C x c : ℝ} {b : Logbook A C x}

/-- From the matrix dated by the observer's proper time, recover both
the area time and the logarithm of the radial twist potential. -/
theorem Actual.area (p : Actual g b) (f : Axes b) {j : ℕ → ℕ} {t : ℕ → ℝ}
    (r : Series b.a b.particle C b.d atTop j t) (hm : moving b.a.o c (b.θ 0) b.start) :
    Cost.Reads atTop b.a.o t (fun i => f.weyl g (b.age (t i))) := by
  refine (Cost.geodesic b.geodesic r hm).congr ?_
  filter_upwards [r.arc] with i hi
  have ht := b.geodesic.zero.ge.trans (active hi)
  refine ⟨(p.read_noise f ht).exactRadius,?_⟩
  have hv := b.geodesic.unit _ ht
  have hu := Gauge.rotation (f.ortho _ ht) hv (f.time _ ht)
  rw [Axes.weyl,b.at_age ht,Axes.matrix,Gauge.rest_change _ _ (f.ortho _ ht) hv,
    Gauge.unmapped,Gauge.power_eq hu,p.measurement _ ht]
  rfl

theorem Actual.area_both (p : Actual g b) (f : Axes b)
    (hm : moving b.a.o c (b.θ 0) b.start) :
    Cost.Reads atTop b.a.o b.w.bit (fun i => f.weyl g (b.beat i)) ∧
    Cost.Reads atTop b.a.o b.w.hit (fun i => f.weyl g (b.pulse i)) :=
  ⟨p.area f b.era hm,p.area f b.passages hm⟩

end
end Tidal.Letter
