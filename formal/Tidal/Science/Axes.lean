import Tidal.Science.Actual
import Tidal.Gauge.Signal

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Tides Gauge

variable {A C x t : ℝ} {g : Weaver.Metric} {b : Logbook A C x}

/-- An arbitrary orthonormal triad attached to the observer. A gyroscope
is unnecessary: continuity suffices even for transversality. -/
structure Axes (b : Logbook A C x) where
  e : ℝ → Frame.Axis → Boost.Four
  ortho : ∀ t ≥ 0, Ortho (e t)
  time : ∀ t ≥ 0, e t Frame.Axis.O = (b.v t).atAxis
  cont : ∀ t > 0, ContinuousAt e t

def Axes.standard (b : Logbook A C x) : Axes b where
  e t := Boost.boost (b.v t)
  ortho t ht := Boost.orthonormal (b.geodesic.unit t ht)
  time _ _ := rfl
  cont t ht := by
    have hG : ContinuousAt (fun u => (b.v u).G) t := (b.geodesic.law _ ht.le Frame.Axis.O).continuousAt
    have hx : ContinuousAt (fun u => (b.v u).x) t := (b.geodesic.law _ ht.le Frame.Axis.X).continuousAt
    have hy : ContinuousAt (fun u => (b.v u).y) t := (b.geodesic.law _ ht.le Frame.Axis.Y).continuousAt
    have hb : ContinuousAt (fun u => (b.v u).b) t := (b.geodesic.law _ ht.le Frame.Axis.B).continuousAt
    have hg : ContinuousAt (fun u => Boost.gain (b.v u)) t :=
      continuousAt_const.div (hG.add_const 1) (add_pos (b.geodesic.unit _ ht.le).1 one_pos).ne'
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    cases i <;> cases j <;> simp only [Boost.boost,Boost.basis,Boost.row,Particle.Velocity.atAxis] <;>
      fun_prop

def Axes.matrix (f : Axes b) (g : Weaver.Metric) (t : ℝ) :=
  Gauge.measured g (Weaver.radius (b.point t)) (f.e t)

def Axes.index (f : Axes b) (g : Weaver.Metric) (t : ℝ) := special (f.matrix g t)

theorem Axes.parts (f : Axes b) (g : Weaver.Metric) (ht : 0 ≤ t) :
    (f.index g t).re = (indexAt g b t).re ∧
    (f.index g t).im = orientation (f.e t)*(indexAt g b t).im ∧
    ((f.index g t).im = 0 ↔ (indexAt g b t).im = 0) := by
  have h := f.ortho t ht
  have hv := b.geodesic.unit t ht
  rw [Axes.index,Axes.matrix,(observer _ _ h hv).1]
  exact ⟨(coordinates h _).1,(coordinates h _).2,crossing h _⟩

namespace Actual
variable (p : Actual g b)
include p

theorem axes (f : Axes b) (ht : 0 ≤ t) :
    Matrix.trace ((f.matrix g t)^2) ≠ 0 ∧
    Spectral.IsScale (f.matrix g t) (Cutoff.K b.a.o b.θ t) ∧
    Spectral.ratio (f.matrix g t) = Spectral.ratio (b.tide t) ∧
    Optics.balance (f.matrix g t) = Optics.balance (b.tide t) ∧
    Instant.prediction (f.matrix g t) = Instant.prediction (b.tide t) := by
  have hv := b.geodesic.unit t ht
  have ho := f.ortho t ht
  have he := observer g (Weaver.radius (b.point t)) ho hv
  have hc := Gauge.clocks g (Weaver.radius (b.point t)) ho hv (f.time t ht)
  rw [p.measurement t ht] at hc
  exact ⟨(denominator _ _ ho hv).mpr (p.regular ht),Gauge.scale he.2.1 (p.scale ht),
    he.2.2.trans (congrArg Spectral.ratio (p.measurement t ht)),hc⟩

theorem cuts (f : Axes b) (ht : 0 ≤ t) :
    (((f.index g t).im = 0 ∧ 1 < (f.index g t).re) ↔ ∃ k, t = b.w.bit k) ∧
    (((f.index g t).im = 0 ∧ (f.index g t).re < 0) ↔
      ∃ i, b.w.initial ≤ i ∧ t = b.w.hit i) := by
  rw [(f.parts g ht).1,(f.parts g ht).2.2]
  exact ⟨p.marker ht,p.pulse ht⟩

theorem read (f : Axes b) (k : ℕ) :
    (b.word k = true ↔ 27/2 < (f.index g (b.w.bit k)).re) ∧
    b.reading k = Ranks.decode (f.index g (b.w.bit k)).re ∧
    b.length k = {t | t ∈ Ioo (b.w.bit k) (b.w.bit (k+1)) ∧
      (f.index g t).im = 0 ∧ (f.index g t).re < 0}.ncard := by
  have ht := b.geodesic.zero.ge.trans (b.w.start k)
  rw [(f.parts g ht).1]
  refine ⟨p.test k,p.reading k,congrArg Set.ncard ?_⟩
  ext t
  simp only [Logbook.events,mem_ofPred_eq]
  refine and_congr_right fun hi => ?_
  have hu := ht.trans hi.1.le
  rw [(f.parts g hu).1,(f.parts g hu).2.2,p.sample hu]
  rfl

theorem oriented (f : Axes b) (ht : 0 < t) (hz : Spectral.Outside (f.index g t)) :
    ∃ d ≠ 0, HasDerivAt (fun u => (f.index g u).im) d t := by
  unfold Spectral.Outside at hz
  rw [(f.parts g ht.le).1,(f.parts g ht.le).2.2] at hz
  obtain ⟨d,hd,hd'⟩ := p.transverse ht hz
  have ho : ∀ᶠ u in 𝓝 t, Ortho (f.e u) := (lt_mem_nhds ht).mono fun u hu => f.ortho _ hu.le
  refine Gauge.transverse (dichotomy (f.ortho _ ht.le)) ?_ hd hd'
  filter_upwards [lt_mem_nhds ht,orientation_near ho (f.cont _ ht)] with u hu hh
  rw [← hh]
  exact (f.parts g hu.le).2.1

end Actual

end
end Tidal.Letter
