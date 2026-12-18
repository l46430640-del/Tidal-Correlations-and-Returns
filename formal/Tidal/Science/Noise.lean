import Tidal.Science.Chronometer
import Tidal.Science.Cubic
import Tidal.Precision.Arbitrary

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Instant Particle Precision
variable {g : Weaver.Metric} {A C x c t : ℝ} {b : Logbook A C x}

namespace Actual
variable (p : Actual g b)
include p

theorem read_noise (f : Axes b) (ht : 0 ≤ t) :
    Same (f.weyl g (b.age t)) (b.tide t) := by
  have hh := triad g (Weaver.radius (b.point t)) (f.ortho t ht)
    (b.geodesic.unit t ht) (f.time t ht)
  rw [p.measurement t ht] at hh
  rw [Axes.weyl,b.at_age ht]
  exact hh

theorem sensitivity (f : Axes b) {j : ℕ → ℕ} {t : ℕ → ℝ}
    (r : Series b.a b.particle C b.d atTop j t) (hm : moving b.a.o c (b.θ 0) b.start) :
    let W i := f.weyl g (b.age (t i))
    Cost atTop (fun i => b.a.o.T (t i)) W ∧ Price atTop b.a.o t W := by
  have hh := r.arc.mono fun _ hi => p.read_noise f (b.geodesic.zero.ge.trans (active hi))
  exact ⟨(Precision.geodesic b.geodesic r hm).congr hh,
    (geodesic_price b.geodesic r hm).congr (hh.mono fun _ hi => hi.exactRadius)⟩

/-- Any sequence using the announcement or the bit in each era. -/
theorem digits (f : Axes b) {t : ℕ → ℝ}
    (ht : ∀ i, t i = b.w.bit i ∨ t i = b.w.hit (b.j i))
    (hm : moving b.a.o c (b.θ 0) b.start) {S : Set ℝ} (hr : Watch.Regular S) (hx : x ∈ S) :
    Tendsto (fun i => Precision.digits (f.weyl g (b.age (t i)))/i) atTop (𝓝 Entropy.h) := by
  have he (i) : t i ∈ arc b.a (b.j i) ∧ Tides.event (sampleAt b.a b.particle (t i)) := by
    rcases ht i with hh|hh <;> rw [hh]
    · exact ⟨(b.record.bit i).1,.inr (b.record.bit i).2⟩
    have hb := b.record.hit _ (b.paired_event i).1
    exact ⟨hb.1,.inl hb.2⟩
  have r : Series b.a b.particle C b.d atTop b.j t :=
    ⟨b.track.toControlled,b.era.late,.of_forall fun i => (he i).1,b.clear,
      .of_forall fun i => ((b.track.full _).speed _ (he i).1).1,.of_forall fun i => (he i).2⟩
  exact (p.sensitivity f r hm).2.entropy b.track.tail b.chain
    (.of_forall fun i => arc_slot (he i).1) hr hx


theorem stable (f : Axes b) {j : ℕ → ℕ} {t : ℕ → ℝ}
    (r : Series b.a b.particle C b.d atTop j t)
    (hm : moving b.a.o c (b.θ 0) b.start) :
    Resilient atTop (fun i => b.a.o.T (t i)) (fun i => f.weyl g (b.age (t i))) := by
  intro ε hε
  obtain ⟨d,hd,he⟩ := geodesic_resilient b.geodesic r hm ε hε
  refine ⟨d,hd,?_⟩
  filter_upwards [r.arc,he] with i hi hh
  have ht := b.geodesic.zero.ge.trans (active hi)
  have hv := b.geodesic.unit _ ht
  have hu := Gauge.rotation (f.ortho _ ht) hv (f.time _ ht)
  rw [Axes.weyl,b.at_age ht,Axes.matrix,Gauge.rest_change _ _ (f.ortho _ ht) hv,p.measurement _ ht]
  exact hh.triad hu _

end Actual

end
end Tidal.Letter
