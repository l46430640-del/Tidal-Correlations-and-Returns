import Tidal.Scan.Experiment
import Tidal.Science.Main
import Tidal.Sensor.Sites

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open Deviation (bit median)
open scoped Classical ENNReal

open Letter Domain Torus
open Selection (Launch datum selected)
variable {δ d C σ l m c x y a : ℝ} {u : Flux.Base} {D D' : Set ℝ}
  {p : Letter.Family δ d C σ l c u D} {q : Letter.Family δ d C σ m c u D'}
  {v t : Particle.Velocity} {w : ℕ → ℕ → ℝ}

structure Station {A C z : ℝ} (g : Weaver.Metric) (b : Logbook A C z)
    (x : ℝ) (v : Particle.Velocity) (d : ℝ) : Prop extends Actual g b where
  clearance : Sensor.Clear (Data.margin d) b
  position : b.θ 0 = x
  initial : b.start = v
  marginal : Marginal b
  reads : ∀ f : Axes b, Readings g f

theorem Station.scan {A C z : ℝ} {g : Weaver.Metric} {b : Logbook A C z}
    (hb : Station g b x v d) (f : Axes b) (j : ℕ → Scan.Cut) :
    Scan.word (f.signal g) j = bits z ∧ Scan.lengths (f.signal g) j = digit z :=
  ⟨((hb.reads f).bits j).trans b.word_eq,((hb.reads f).digits j).trans b.digits⟩

def ApartOn (p : Letter.Family δ d C σ l c u D) (ε : ℝ)
    {s r : ℝ} (b : Logbook (u 0) C s) (e : Logbook (u 0) C r) :=
  ∀ i ≥ 0, ∀ j ≥ 0, ∀ h k : Group2,
    ¬p.communicates_on ε (event (b.point i) h) (event (e.point j) k) ∧
    ¬p.communicates_on ε (event (e.point j) k) (event (b.point i) h)

theorem transplant (p : Letter.Family δ d C σ l c u D)
    {r : Logbook (u 0) C a} (h : q.experiment.Right 0 r) :
    patch (p.world (m-l)).space r.a.o c r.θ := by
  have ha : Launch r.a (datum u (l+(m-l))) := by
    rw [add_sub_cancel]
    exact h.1.symm ▸ q.experiment.base.1
  have hθ : r.θ r.a.o.a ∈ Data.second d := by rw [r.geodesic.zero]; exact h.2
  refine local_copy (fun _ ht => (p.setup.right ha hθ r.path ht).2) ?_
  intro s hs z hz
  exact agreement (by simp : |(-1:ℝ)| = 1) ha hs r.track.tail (p.world (m-l)).evolves
    (fun _ ht => Data.cover_right p.setup.arcs.buffer ha ht c) hz

theorem separate {b : Logbook (u 0) C (Selection.record u l)} {r : Logbook (u 0) C a}
    (h : p.experiment.Left b) (he : q.experiment.Right 0 r) :
    ApartOn p (m-l) b r := by
  intro i hi j hj s e
  have hm : l+(m-l) ∈ selected C σ u := by rw [add_sub_cancel]; exact q.selection.base
  obtain ⟨hh,ht⟩ := Causal.isolated p.setup.toSetup (p.world (m-l)).evolves
    p.selection.base hm h.2 he.2
    (Causal.include_path (b.connected (p.left h (m-l)) hi))
    (Causal.include_path (r.connected (transplant p he) hj))
  exact ⟨fun k => hh (sends.reaches k (proj ..) (proj ..)),
    fun k => ht (sends.reaches k (proj ..) (proj ..))⟩

theorem transfer {b : Logbook (u 0) C (Selection.record u l)}
    (h : p.experiment.Left b) (hr : Ready (u 0) C d)
    {b' : Logbook (u 0) C (Selection.record u m)}
    {r : ∀ ε, Logbook (u 0) C (phases u m D' ε)}
    (z : q.Pairing w x y v t b' r) :
    ∃ e : Logbook (u 0) C (Selection.record u m),
      Station (p.world (m-l)).g e y t d ∧ ApartOn p (m-l) b e := by
  have law := q.selection.law
  have hu := z.printed.2 0
  have hw := actual (transplant p hu)
  have hr' := z.there 0 (.inl rfl)
  have hs : Station (p.world (m-l)).g (r 0) y t d := by
    obtain ⟨_,_,h₀⟩ := law.exists
    obtain ⟨S,hS,hx,_⟩ := law.control
    exact ⟨hw,(z.sites 0 (.inl rfl)).2.1,
      hr'.position,hr'.initial,z.statistics.original.localLaw,
      hw.readings ((z.warnings hr).2 0)
      (by rw [law.zero]; exact h₀.left) hS (by rwa [law.zero])⟩
  rw [← law.zero]
  exact ⟨r 0,hs,separate h hu⟩

def Network (p : Letter.Family δ d C σ l c u D) (E : Set ℝ) :=
  ∀ x ∈ Data.first d, ∀ y ∈ Data.second d, ∀ v t : Particle.Velocity, v.unit → t.unit →
    ∃ b : Logbook (u 0) C (Selection.record u l),
      (∀ ε, Station (p.world ε).g b x v d) ∧ ∀ m ∈ E,
        ∃ e : Logbook (u 0) C (Selection.record u m),
          Station (p.world (m-l)).g e y t d ∧ ApartOn p (m-l) b e

theorem network (h : p.Complete w) (hr : Ready (u 0) C d) {E : Set ℝ}
    (hu : ∀ m ∈ E, ∃ D', ∃ q : Letter.Family δ d C σ m c u D', q.Complete w) :
    Network p E := by
  intro x hx y hy v t hv ht
  obtain ⟨b,r,z⟩ := h.pair x hx y hy v t hv ht
  have hc := (z.sites 0 (.inl rfl)).1.1
  refine ⟨b,fun ε => ⟨(z.here ε).toActual,hc,(z.here ε).position,
    (z.here ε).initial,z.statistics.localLaw,z.here_all ε⟩,fun m hm => ?_⟩
  obtain ⟨D',q,hq⟩ := hu m hm
  obtain ⟨b',r',z'⟩ := hq.pair x hx y hy v t hv ht
  exact transfer z.printed.1 hr z'

end
end Tidal.Echo
