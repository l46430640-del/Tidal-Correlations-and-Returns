import Tidal.Tetrad.Frame
import Tidal.Precision.Frame
import Tidal.Gauge.Signal
import Tidal.Generic.Excerpt

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tetrad
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Tidal.Frame Tides
open Particle (Velocity)
open Boost (Four)
open Gauge (Ortho Rotation parity spatial)
open scoped Classical Matrix
variable {s : Model} {r : Reference} {K t x T : ℝ} {M N U : Mat} {v : Velocity} {e : Axis → Four}

open Instant

theorem shape (h : Ortho e) (hu : Rotation U) (M : Mat) (low : Bool) :
    Instant.shape (rotate e U M) low = Instant.shape M low := by
  simp only [Instant.shape,Instant.U,Spectral.recover,index e hu,(Gauge.coordinates h _).1]

theorem time (h : Ortho e) (hu : Rotation U) (M : Mat) :
    Rest.gain (rotate e U M) = Rest.gain M ∧ Rest.time (rotate e U M) = Rest.time M := by
  have hl : Rest.earlyCut (rotate e U M) = Rest.earlyCut M := by
    rw [Rest.earlyCut,Rest.earlyCut,index e hu,(Gauge.coordinates h _).1]
  simp only [Rest.gain,Rest.time,Rest.forecast,Rest.estimate,prediction,hl,read e hu,
    shape h hu,and_self]

theorem same (h : Ortho e) (hu : Rotation U) (M : Mat) :
    Precision.Same (rotate e U M) M := by
  have hl : Precision.early (rotate e U M) = Precision.early M := by
    rw [Precision.early,Precision.early,index e hu,(Gauge.coordinates h _).1]
  constructor
  · simp only [Precision.radius,Precision.slack,Precision.invariant,traces e hu,Gauge.norm]
    rw [rotate,Gauge.unmapped,Gauge.power_eq hu]
  all_goals simp only [Precision.tolerance,Precision.Gstar,Precision.coefficient,hl,
    read e hu,shape h hu]

namespace Related
variable (h : Related K M N)
include h

theorem parts : (special N).re = (special M).re ∧
    ((special N).im = 0 ↔ (special M).im = 0) ∧ ‖special N‖ = ‖special M‖ := by
  obtain ⟨hk,e,U,he,hu,rfl⟩ := h
  rw [index e hu,(Symmetry.dials hk M).1]
  exact ⟨(Gauge.coordinates he _).1,Gauge.crossing he _,Gauge.norm e _⟩

theorem dials : Rest.gain N = Rest.gain M ∧ Rest.time N = Rest.time M/K := by
  obtain ⟨hk,e,U,he,hu,rfl⟩ := h
  rw [(time he hu _).1,(time he hu _).2]
  exact Rest.scale hk M

theorem precision : Precision.Same N M := by
  obtain ⟨hk,e,U,he,hu,rfl⟩ := h
  have hh := same he hu ((K:ℂ)^2 • M)
  have hp := Precision.scale (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne')) M
  exact ⟨hh.exactRadius.trans hp.exactRadius,hh.gain.trans hp.gain,
    hh.prediction.trans hp.prediction⟩

theorem usable : Rest.usable N ↔ Rest.usable M := by
  rw [Rest.usable_iff,h.dials.1,Rest.usable_iff]

theorem cuts : (Generic.lower (special N) ↔ Generic.lower (special M)) ∧
    (Generic.upper (special N) ↔ Generic.upper (special M)) := by
  simp only [Generic.lower,Generic.upper,h.parts.1,h.parts.2.1,and_self]

end Related

end
end Tidal.Tetrad
