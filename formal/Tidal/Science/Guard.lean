import Tidal.Science.Noise
import Tidal.Advance.Forecast
import Tidal.Guard.Observer

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Tides Instant Particle

variable {g : Weaver.Metric} {A C x : ℝ} {b : Logbook A C x}

namespace Logbook
variable (b : Logbook A C x)

theorem announcements :
    Series b.a b.particle C b.d atTop b.j (b.w.hit ∘ b.j) := by
  have ht := b.chain.increasing.tendsto_atTop
  exact ⟨b.track.toControlled,b.era.late,ht.eventually b.passages.arc,b.clear,
    ht.eventually b.passages.buffer,ht.eventually b.passages.event⟩

theorem early_strong : ∀ᶠ i in atTop, 1 ≤ b.P i := by
  filter_upwards [b.early_error,Watch.decimal_precision.top.eventually (eventually_ge_atTop 0)]
    with i hi hh
  have hl := Tube.P_ge (b.chain.point.iter i).1
  unfold Tube.P at hl
  linarith [(abs_le.mp hi).1,exp_le_one_iff.mpr (neg_nonpos.mpr hh)]

end Logbook

namespace Actual
variable (p : Actual g b)
include p

theorem magnitudes (f : Axes b) (i : ℕ) :
    ‖f.signal g (b.lead i)‖ = b.P i ∧ ‖f.signal g (b.beat i)‖ = b.E i := by
  obtain ⟨_,h₁,h₂⟩ := p.precursor f i
  have ha := (p.encounters f (b.lead_in i)).2.mpr ⟨_,(b.paired_event i).1,rfl⟩
  have hb := (p.encounters f (b.beat_in i)).1.mpr ⟨_,rfl⟩
  have h (z : ℂ) (hz : z.im = 0) : ‖z‖ = |z.re| := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    congr 1
    exact Complex.ext rfl hz
  rw [h _ ha.1,h _ hb.1,abs_of_neg ha.2,abs_of_pos (zero_lt_one.trans hb.2)]
  exact ⟨h₁.symm,h₂.symm⟩

theorem controlled (f : Axes b) {t : ℕ → ℝ} (r : Series b.a b.particle C b.d atTop b.j t)
    (hs : ∀ᶠ i in atTop, 1 ≤ ‖f.signal g (b.age (t i))‖) :
    ∀ᶠ i in atTop, Guard.Protects (f.weyl g (b.age (t i))) := by
  have h := Guard.geodesic b.geodesic r (.of_forall b.chain.right)
  filter_upwards [h,r.arc,hs] with i hi ht he
  refine Guard.protects ?_ he
  have hv := b.geodesic.zero.ge.trans (active ht)
  rw [f.at_age _ hv,Axes.matrix,Gauge.rest_change _ _ (f.ortho _ hv) (b.geodesic.unit _ hv),
    p.measurement _ hv]
  exact (hi.triad (Gauge.rotation (f.ortho _ hv) (b.geodesic.unit _ hv) (f.time _ hv)) _).1

theorem guard_digit (f : Axes b) :
    ∀ᶠ i in atTop, Guard.Protects (f.weyl g (b.lead i)) ∧
      Guard.Protects (f.weyl g (b.beat i)) := by
  exact (p.controlled f b.announcements (b.early_strong.mono fun i hi =>
    hi.trans_eq (p.magnitudes f i).1.symm)).and (p.controlled f b.era
      (.of_forall fun i => (b.E_gt i).le.trans_eq (p.magnitudes f i).2.symm))

end Actual

end
end Tidal.Letter
