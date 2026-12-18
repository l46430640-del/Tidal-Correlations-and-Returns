import Tidal.Advance.Depth

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Selection Data
open Instant Particle Tides Spectral Residue

open Watch

variable {A C x c : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {M r : ℕ → ℝ}

/-- The reported scalar may be a height with relative uncertainty
or a modulus ratio minus one with absolute uncertainty. -/
def Axes.Handed (f : Axes b) (g : Weaver.Metric) (i : ℕ) (ε z : ℝ) :=
  (∃ u, |u+(f.signal g (b.lead i)).re| ≤ ε*(-(f.signal g (b.lead i)).re) ∧
    z = Tube.phaseP u) ∨
  (∃ v, |v-(f.signal g (b.beat i)).re| ≤ ε*(f.signal g (b.beat i)).re ∧
    z = Tube.phaseE v) ∨
  |z - (ratio (f.weyl g (b.lead i))-1)| ≤ ε ∨
  |z - (ratio (f.weyl g (b.beat i))-1)| ≤ ε

namespace Actual
variable (p : Actual g b)
include p

theorem shape_measured (f : Axes b) {t : ℝ} (ht : 0 ≤ t) (he : event (body b.a b.θ t)) :
    ratio (f.weyl g (b.age t))-1 = b.phaseAt t := by
  rw [f.at_age _ ht,(p.axes f ht).2.2.1]
  have hr := b.geodesic.zero.le.trans ht
  exact congrArg (· - 1) (recovery (Tidal.Frame.pose_valid hr _) (Tidal.Frame.lapse_pos hr _)
    (b.geodesic.unit t ht) he).1

theorem handed (f : Axes b) (i : ℕ) (ε z : ℝ) :
    f.Handed g i ε z ↔ b.Input i ε z := by
  have ht := b.geodesic.zero.ge.trans (b.w.begin (b.j i))
  have hp := (b.record.hit _ (b.paired_event i).1).2
  have he := (b.record.bit i).2
  rw [Axes.Handed,← or_assoc,Logbook.Input,p.reports f]
  simp only [Logbook.lead,Logbook.pulse,Logbook.beat,Function.comp_apply]
  rw [p.shape_measured f ht (.inl hp),p.shape_measured f (b.bit_pos i).le (.inr he)]

theorem ahead (f : Axes b) (hx : Watch.Typical x) (hm : Watch.Precision M) (h : b.Within M)
    (hr : ∀ᶠ i in atTop, f.Handed g i (exp (-M i)) (r i)) : b.Ahead r M :=
  b.ahead hx hm h (hr.mono fun i hi => (p.handed f i _ _).mp hi)

end Actual

end
end Tidal.Letter
