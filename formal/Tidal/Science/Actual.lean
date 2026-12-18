import Tidal.Science.Family
import Tidal.Boost.Regular

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The spectral scale and both tests on the measured matrix.
In particular the denominator of the speciality index is nonzero
throughout these records, including the launch. -/

open Tides
variable {g : Weaver.Metric} {A C x t : ℝ} {b : Logbook A C x}

def instrument (g : Weaver.Metric) (b : Logbook A C x) (t : ℝ) :=
  Vacuum.reading g (Weaver.radius (b.point t)) (b.v t)

def indexAt (g : Weaver.Metric) (b : Logbook A C x) (t : ℝ) :=
  special (instrument g b t)

namespace Actual
variable (p : Actual g b)
include p

theorem sample (ht : 0 ≤ t) : indexAt g b t = S (body b.a b.θ t) := by
  have hf := b.geodesic.zero.le.trans ht
  rw [indexAt,instrument,p.measurement _ ht]
  exact Boost.index (b.geodesic.unit t ht) (Frame.pose_valid hf _) (Frame.lapse_pos hf _)

theorem scale (ht : 0 ≤ t) :
    Spectral.IsScale (instrument g b t) (Cutoff.K b.a.o b.θ t) := by
  rw [instrument,p.measurement _ ht]
  exact (Cutoff.measured _ (b.geodesic.zero.le.trans ht)).sim
    (Boost.orthogonal (b.geodesic.unit _ ht))

theorem regular (ht : 0 ≤ t) : Matrix.trace ((instrument g b t)^2) ≠ 0 := by
  have ha := b.geodesic.zero.le.trans ht
  obtain ⟨j,hj⟩ := Pulse.cover (b.track.launch.le.trans ha)
  obtain ⟨v,_,he⟩ := (b.track.full j).inspect hj
  rw [instrument,p.measurement _ ht]
  exact (Boost.regular (b.geodesic.unit _ ht) (Frame.pose_valid ha (b.θ t))
    (Frame.lapse_pos ha (b.θ t))).mpr he.1
theorem marker (ht : 0 ≤ t) :
    ((indexAt g b t).im = 0 ∧ 1 < (indexAt g b t).re) ↔ ∃ k, t = b.w.bit k := by
  rw [p.sample ht]
  constructor
  · intro hu
    obtain ⟨i,hi⟩ := Pulse.cover ((b.track.launch.trans b.geodesic.zero).le.trans ht)
    obtain ⟨k,_,hk⟩ := b.record.ends i _ ⟨hi,hu⟩
    exact ⟨k,hk⟩
  rintro ⟨k,rfl⟩
  exact (b.record.bit k).2

theorem pulse (ht : 0 ≤ t) :
    ((indexAt g b t).im = 0 ∧ (indexAt g b t).re < 0) ↔
      ∃ i, b.w.initial ≤ i ∧ t = b.w.hit i := by
  rw [p.sample ht]
  constructor
  · intro hu
    obtain ⟨i,hi⟩ := Pulse.cover ((b.track.launch.trans b.geodesic.zero).le.trans ht)
    exact ⟨i,b.record.hits i _ ⟨hi,hu⟩⟩
  rintro ⟨i,hi,rfl⟩
  exact (b.record.hit i hi).2

theorem test (k : ℕ) : b.word k = true ↔ 27/2 < (indexAt g b (b.w.bit k)).re := by
  rw [p.sample (b.geodesic.zero.ge.trans (b.w.start k))]
  exact decide_eq_true_iff

theorem reading (k : ℕ) : b.reading k = Ranks.decode (indexAt g b (b.w.bit k)).re := by
  rw [p.sample (b.geodesic.zero.ge.trans (b.w.start k))]
  rfl

theorem transverse (ht : 0 < t)
    (hz : (indexAt g b t).im = 0 ∧ ((indexAt g b t).re < 0 ∨ 1 < (indexAt g b t).re)) :
    ∃ d ≠ 0, HasDerivAt (fun u => (indexAt g b u).im) d t := by
  have ha := b.geodesic.zero.le.trans ht.le
  obtain ⟨i,hi⟩ := Pulse.cover (b.track.launch.le.trans ha)
  obtain ⟨v,hθ,hc⟩ := (b.track.full i).inspect hi
  rw [p.sample ht.le] at hz
  have he : Tides.event (body b.a b.θ t) := hz.2.imp (And.intro hz.1) (And.intro hz.1)
  refine ⟨_,?_,(imag_deriv (dS ha hθ hc.1)).congr_of_eventuallyEq ?_⟩
  · rcases hc.2.1 (.inl he) with h|h
    · exact right_ne_zero_of_mul h.2.1.ne'
    exact right_ne_zero_of_mul h.2.1.ne
  filter_upwards [lt_mem_nhds ht] with y hy
  exact congrArg Complex.im (p.sample hy.le)

end Actual

end
end Tidal.Letter
