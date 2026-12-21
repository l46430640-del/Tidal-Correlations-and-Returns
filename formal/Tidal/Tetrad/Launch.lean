import Tidal.Tetrad.Dials
import Tidal.Transport.Typical
import Tidal.Belt.Tracks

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

open Pilot (Plane)
open FreeFall (track tangentAt)
open Transport Scattering
variable {μ q ξ : Plane} {l d C L : ℝ}

def Attached (s : Model) (μ q : Plane) (T : ℝ) (e : Axis → Four) :=
  Ortho e ∧ e .O = (tangentAt s μ q T).atAxis

def reading (s : Model) (μ q : Plane) (T : ℝ) (e : Axis → Four) :=
  s.rest (T,FreeFall.track s μ q T) e

def Fast (s : Model) (μ q : Plane) := μ 0 ≠ 0 ∨ μ 1 ≠ 0 ∨ residual s μ q ≠ 0

def angle (s : Model) (r : Reference) (μ q : Plane) :=
  Scattering.angle r.o r.offset (launch s r μ q)

def velocity (s : Model) (r : Reference) (μ q : Plane) :=
  Scattering.u r.o r.offset (launch s r μ q)

theorem attached (h : Radial s r) (ht : 0 ≤ t) (he : Attached s μ q (r.clock t) e) :
    Related (factor s r) (Instant.matrix r.o (angle s r μ q) (velocity s r μ q) t)
      (reading s μ q (r.clock t) e) := by
  have hv : (tangentAt s μ q (r.clock t)).unit := (h.geodesic μ q).unit _ ht
  have hr := observe (h.copy ht (FreeFall.track s μ q (r.clock t))) hv he.1 he.2
  have hx : angle s r μ q t = r.angle (FreeFall.track s μ q (r.clock t)) := (h.normalized ht μ q).1
  have hu : velocity s r μ q t = tangentAt s μ q (r.clock t) := h.velocity ht μ q
  rw [h.units] at hr
  rw [Instant.matrix,hx,hu]
  exact hr

theorem launched (h : Radial s r) (hw : Optical.Travel r.o l) (μ q : Plane) :
    Belt.launched r.o (Transport.mark r μ) (inject s r μ q) ↔ Fast s μ q := by
  rw [Belt.launched,h.terminal_pair hw]
  change μ 0 ≠ 0 ∨ exp r.κ*μ 1 ≠ 0 ∨ scale s r*residual s μ q ≠ 0 ↔ _
  simp only [Fast,ne_eq,mul_eq_zero,(exp_pos _).ne',(scale_pos s r).ne',false_or]

def remaining (s : Model) (μ q : Plane) (T : ℝ) :=
  duration s ((μ,q),0) - elapsed s μ q T

theorem elapsed_eq (h : Radial s r) (ht : 0 ≤ t) (μ q : Plane) :
    elapsed s μ q (r.clock t) =
      Particle.proper r.o (angle s r μ q) (velocity s r μ q) t / factor s r :=
  (eq_div_iff_mul_eq (factor_pos s r).ne').mpr
    ((mul_comm ..).trans (h.clock ht ((μ,q),0)))

theorem remaining_eq (h : Radial s r) (hw : Optical.Travel r.o l) (ht : 0 ≤ t) (μ q : Plane) :
    remaining s μ q (r.clock t) =
      Duration.left r.o (angle s r μ q) (velocity s r μ q) t / factor s r := by
  rw [remaining,elapsed_eq h ht,Duration.left,sub_div]
  congr 1
  exact (eq_div_iff_mul_eq (factor_pos s r).ne').mpr
    ((mul_comm ..).trans (h.times hw ((μ,q),0)).2)

end
end Tidal.Tetrad
