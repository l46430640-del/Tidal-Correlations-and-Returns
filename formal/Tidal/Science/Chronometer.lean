import Tidal.Science.Signal
import Tidal.Rest.Regime

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! At either type of crossing the same local matrix forecasts
two physical times. The threshold requires neither launch data
nor a choice of a continuous eigenbasis. -/

open Instant Particle
variable {g : Weaver.Metric} {A C x c t : ℝ} {b : Logbook A C x}

namespace Actual
variable (p : Actual g b)
include p

theorem dials (f : Axes b) (ht : 0 ≤ t) :
    Rest.gain (f.weyl g (b.age t)) = Rest.gain (b.tide t) ∧
    Rest.time (f.weyl g (b.age t)) = Rest.time (b.tide t) := by
  have hh := Rest.triad g (Weaver.radius (b.point t)) (f.ortho t ht)
    (b.geodesic.unit t ht) (f.time t ht)
  rw [p.measurement t ht] at hh
  rw [Axes.weyl,b.at_age ht]
  exact hh

/-- Any event sequence, including mixtures of the two signs.
The end of each timed interval need only be past the turn. -/
theorem single (f : Axes b) {j : ℕ → ℕ} {t u : ℕ → ℝ}
    (r : Series b.a b.particle C b.d atTop j t)
    (hu : ∀ᶠ i in atTop, crest b.a (j i) ≤ u i) (c : ℝ) :
    Rest.Forecast atTop (fun i => b.a.o.T (t i)) (fun i => f.weyl g (b.age (t i)))
      (fun i => b.endTime-b.age (t i)) (fun i => b.age (u i)-b.age (t i))
      (moving b.a.o c (b.θ 0) b.start) := by
  have hh := Rest.geodesic b.geodesic r hu c
  exact Rest.Forecast.congr hh
    (r.arc.mono fun _ hi => p.dials f (b.geodesic.zero.ge.trans (active hi)))

end Actual

def ClockAt (b : Logbook A C x) (t : ℕ → ℝ) (W : ℝ → Tides.Mat) (fast : Prop) :=
  Rest.Forecast atTop (fun i => b.a.o.T (t i)) (fun i => W (b.age (t i)))
    (fun i => b.endTime-b.age (t i)) (fun i => b.age (t (i+1))-b.age (t i)) fast

theorem Actual.both_clocks (p : Actual g b) (f : Axes b) (c : ℝ) :
    let fast := moving b.a.o c (b.θ 0) b.start
    ClockAt b b.w.bit (f.weyl g) fast ∧ ClockAt b b.w.hit (f.weyl g) fast := by
  refine ⟨p.single f (u := b.next) b.era ?_ c,
    p.single f (u := fun i => b.w.hit (i+1)) b.passages ?_ c⟩
  · exact .of_forall fun i => crest_le (b.chain.increasing (Nat.lt_succ_self i))
      (b.record.bit (i+1)).1
  exact .of_forall fun i => crest_le (Nat.lt_succ_self i) (b.record.hitArc (i+1))

end
end Tidal.Letter
