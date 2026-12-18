import Tidal.Science.Readers
import Tidal.Science.Records
import Tidal.Science.Quantitative
import Tidal.Science.Travel
import Tidal.Science.Prefix

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! One spatial metric and one perturbation profile. The set of
amplitudes is fixed before choosing the launch conditions. -/

variable {δ d C σ l c : ℝ} {u : Flux.Base} {D : Set ℝ}
variable {w : ℕ → ℕ → ℝ}

def Schedules (w : ℕ → ℕ → ℝ) (q : Pair) :=
  ∀ n, Recurrence.Trial (w n) q

theorem schedules (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1) :
    ∀ᵐ q ∂area, Schedules w q ∧ Schedules w q.swap := by
  have h : ∀ᵐ q ∂area, Schedules w q := ae_all_iff.mpr fun n => Recurrence.trial (hw n)
  exact h.and (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

def IntegralTest {A x y : ℝ} (b : Logbook A C x) (r : Logbook A C y)
    (w : ℕ → ℕ → ℝ) :=
  ∀ n, (∃ᶠ i in atTop, |residuals b r i| ≤ w n i) ↔ ¬Summable (w n)

namespace Family
variable (p : Family δ d C σ l c u D)

structure Report (w : ℕ → ℕ → ℝ) (x y : ℝ) (v t : Particle.Velocity)
    (b : Logbook (u 0) C (Selection.record u l))
    (r : ∀ ε, Logbook (u 0) C (phases u l D ε)) : Prop where
  printed : p.experiment.Printed b r
  here : ∀ ε, Observed (p.world ε).g b x v
  there : ∀ ε, ε = 0 ∨ ε ∈ D → Observed (p.world ε).g (r ε) y t
  isolated : ∀ ε, ε = 0 ∨ ε ∈ D → ∀ i ≥ 0, ∀ j ≥ 0,
    ¬p.communicates ε (b.point i) ((r ε).point j) ∧
    ¬p.communicates ε ((r ε).point j) (b.point i)
  statistics : Statistics D b r
  quantitative : Quantitative D b r
  tests : ∀ ε ∈ D, IntegralTest b (r ε) w ∧ IntegralTest (r ε) b w

structure Result (w : ℕ → ℕ → ℝ) : Prop where
  left : ∀ ε, ∀ x ∈ Data.first d, Travel (p.world ε).g (p.f 0).o (u 0) x
  right : ∀ ε, ε = 0 ∨ ε ∈ D → ∀ y ∈ Data.second d, Travel (p.world ε).g (p.f ε).o (u 0) y
  stable : ∀ N, ∃ B > u 0, ∃ r > 0, ∀ ε : ℝ, |ε| < r → ∀ y ∈ Data.second d, ∀ v : Particle.Velocity,
    v.unit → Finite.Observed (p.world ε).g (u 0) B (Selection.record u l) N y v
  observers : ∀ x ∈ Data.first d, ∀ y ∈ Data.second d, ∀ v t : Particle.Velocity, v.unit → t.unit →
    ∃ (b : Logbook (u 0) C (Selection.record u l)) (r : ∀ ε, Logbook (u 0) C (phases u l D ε)),
      p.Report w x y v t b r

theorem result (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1)
    (hs : ∀ ε ∈ D, Schedules w (Selection.record u l,phases u l D ε) ∧
      Schedules w (phases u l D ε,Selection.record u l)) : p.Result w := by
  refine ⟨fun ε _ hx => p.reach_left ε hx,fun _ he _ hy => p.reach_right he hy,
    p.prefixes,fun x hx y hy v t hv ht => ?_⟩
  obtain ⟨b,r,h,hx',hv',hb,hr⟩ := p.observers hx hy hv ht
  have a := p.selection.law
  have hg : 0 < max v.G t.G := hv.1.trans_le (le_max_left _ _)
  have hl : b.start.G ≤ max v.G t.G := by rw [hv']; exact le_max_left _ _
  have hu (ε) (hε : ε ∈ D) : (r ε).start.G ≤ max v.G t.G := by
    rw [(hr ε (.inr hε)).2.1]
    exact le_max_right _ _
  refine ⟨b,r,h,fun ε => (hb ε).observed (p.world ε).regular hx' hv',fun ε he => ?_,
    fun ε he _ hi _ hj => p.isolated h.1 (h.2 ε) he hi hj,
    a.statistics b r (h.1.1.trans (h.2 0).1.symm),a.quantitative b r hg hl hu,fun ε hε => ?_⟩
  · obtain ⟨hy',ht',hp⟩ := hr ε he
    exact hp.observed (p.world ε).regular hy' ht'
  exact ⟨fun n => (a.perturbed ε hε).schedule b (r ε) (hw n) ((hs ε hε).1 n),
    fun n => (a.reverse ε hε).schedule (r ε) b (hw n) ((hs ε hε).2 n)⟩

end Family

/-- A countable menu of tolerances can be prescribed, in addition to
the simultaneous continuum of power laws in `Separated`. -/
theorem exists_full_tidal_statistics (hδ : 0 < δ)
    (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧
      0 < volume {l | ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
        ∀ c, ∃ p : Family δ d C σ l c u D, p.Result w} := by
  obtain ⟨d,C,h⟩ := families_for hδ (schedules hw)
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,hd,hm⟩ := h A
  refine ⟨u,σ,hu,hd,hm.trans_le (measure_mono ?_)⟩
  rintro l ⟨D,hs,hc⟩
  obtain ⟨q⟩ := hc 0
  have a := q.selection.law
  refine ⟨D,a.measurable,a.positive,a.full,fun c => ?_⟩
  obtain ⟨p⟩ := hc c
  exact ⟨p,p.result hw hs⟩

end
end Tidal.Letter
