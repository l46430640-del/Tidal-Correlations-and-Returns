import Tidal.Generic.Law
import Tidal.Liouville.Labels
import Tidal.Uniqueness.Torus

open Set Filter Topology Real
namespace Tidal.Generic
noncomputable section
open Turn Turn.State Flux Selection Pulse Letter BianchiIX MeasureTheory
open scoped Classical ENNReal

open Particle Particle.Sky
variable {o w : Orbit} {t C : ℝ} {m : Mark}

/-! A full-measure set of launches in all six lifted phase
coordinates, with the two cyclic coordinates arbitrary. -/

namespace Later
variable (h : Later o w t)
include h

theorem faithful (ht : Data.Tail w C) (m : Mark) : Function.Injective (Liouville.endpoint o m) := by
  intro p q hpq
  rw [← h.endpoint_shift ht p,← h.endpoint_shift ht q] at hpq
  exact sheet_inj m (chart o 0) h.time (Uniqueness.injective ht h.start m hpq)

theorem settlement (ht : Data.Tail w C) : Uniqueness.Terminal o := by
  refine ⟨h.zero,?_,?_,fun m p => (h.lift ht m p).1,h.faithful ht⟩
  · refine unshift (t := t) ((Liouville.vanishes_n ht).congr' ?_)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    rw [← chart_n (h.start.le.trans hs),h.translate hs,
      chart_n (h.zero.le.trans (add_nonneg hs h.time))]
    rfl
  have hh : ∃ l, Tendsto (shift t (Uniqueness.horizon o)) atTop (𝓝 l) := by
    apply Uniqueness.limits ht h.start one_pos
    intro s hs
    refine ⟨_,(Uniqueness.dhorizon h.zero (add_nonneg hs h.time)).comp_add_const s t,?_⟩
    rw [one_mul,h.area hs,abs_of_pos (o.rpos (h.zero.le.trans (add_nonneg hs h.time)))]
  exact hh.imp fun _ hl => unshift hl

end Later

namespace Survey
variable (h : Survey o C)
include h

theorem settlement : Uniqueness.Terminal o := by
  obtain ⟨_,_,_,_,_,_,_,g⟩ := checkpoint h.returns one_pos 0
  exact (g.later h.zero rfl).settlement g.control.tail

theorem plane (m : Mark) : ∃ e : Plane ≃ₜ Plane,
    (e : Plane → Plane) = Liouville.endpoint o m ∧ MeasurePreserving e volume volume := by
  obtain ⟨t,_,_,_,_,_,_,g⟩ := checkpoint h.returns one_pos 0
  have hl := g.later h.zero rfl
  have ht := g.control.tail
  exact (Liouville.uniform_from ht m t (fun p => (hl.lift ht m p).2)).inverse (hl.faithful ht m)

theorem momentum_volume (c : ℝ) :
    Continuous (Liouville.transfer o c) ∧
      MeasurePreserving (Liouville.transfer o c) volume volume := by
  obtain ⟨_,_,_,_,_,_,_,g⟩ := checkpoint h.returns one_pos 0
  have hl := g.later h.zero rfl
  exact Liouville.from_section g.control.tail hl.time c (fun m p => (hl.lift g.control.tail m p).2)

theorem population (c : ℝ) :
    ∀ᵐ z : Liouville.Launch ∂volume, RegularFlight o C (Liouville.label c z.1) z.2 := by
  have hc : Continuous (Liouville.limitMap o c) := (h.momentum_volume c).1.snd
  have hp := Liouville.population c hc (fun m =>
    (passengers h.zero h.returns m).mono fun _ he => ⟨he.2.1,he.1⟩)
  exact hp.mono fun _ hz => h.regular_flight hz.2 hz.1

theorem phase_space (c : ℝ) :
    ∀ᵐ z : Plane × Liouville.Launch ∂volume, RegularFlight o C (Liouville.label c z.2.1) z.2.2 :=
  Measure.quasiMeasurePreserving_snd.ae (h.population c)

end Survey

end
end Tidal.Generic
