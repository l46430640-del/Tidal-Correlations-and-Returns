import Tidal.Transport.Radial
import Tidal.Scattering.Cyclic
import Tidal.FreeFall.Copy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

open Liouville Scattering Uniqueness
open FreeFall (track tangentAt)

def push (r : Reference) (μ : Plane) : Plane := ![μ 0,exp r.κ*μ 1]

def shift (s : Model) (μ : Plane) (x : ℝ) := μ 0*s.b 0 x+μ 1*s.b 1 x

def inject (s : Model) (r : Reference) (μ q : Plane) : Plane :=
  ![r.angle (q 0),scale s r*(q 1-shift s μ (q 0))]

def launch (s : Model) (r : Reference) (μ q : Plane) : Launch :=
  (push r μ,inject s r μ q)

def mark (r : Reference) (μ : Plane) := Particle.mark r.o r.offset (μ 0) (exp r.κ*μ 1)

def path (s : Model) (r : Reference) (μ q : Plane) :=
  ray r.o r.offset (launch s r μ q)

def reduced (s : Model) (r : Reference) (μ q : Plane) :=
  Particle.reduce r.o (r.line (track s μ q)) (tangentAt s μ q ∘ r.clock)

theorem mismatch (r : Reference) (μ : Plane) :
    (mark r μ).k-(mark r μ).c*(mark r μ).m = exp r.κ*(μ 1-r.c*μ 0) := by
  simp only [mark,Particle.mark,Reference.offset,add_sub_cancel_right]
  ring

namespace Radial
variable (h : Radial s r)
include h

theorem geodesic (μ q : Plane) :
    Particle.Geodesic r.o (r.line (track s μ q)) (tangentAt s μ q ∘ r.clock) := by
  have hl (t : ℝ) (ht : 0 ≤ t) :=
    FreeFall.local_law (FreeFall.free s μ q _ (h.after ht)) (h.copy ht _)
  exact ⟨h.zero,fun t ht => (hl t ht).1,fun t ht => (hl t ht).2.1,
    fun t ht => (hl t ht).2.2⟩

theorem given (μ q : Plane) :
    Particle.given r.o r.offset (r.line (track s μ q) 0)
      ((tangentAt s μ q ∘ r.clock) 0) = mark r μ := by
  obtain ⟨hx,hy,hz,_⟩ := FreeFall.launch s μ q
  obtain ⟨hu,hv,hq⟩ := h.potentials le_rfl (q 0)
  simp only [Reference.site,h.start] at hu hv hq
  simp only [Particle.given,Reference.line,Function.comp_apply,h.start,hx,mark,Particle.second,
    Particle.first,hu,hv,hq,hy]
  rw [mul_assoc (exp r.κ) (s.V _),mul_assoc (exp r.κ)
    (s.g.q _),← mul_add,hz]

theorem reduce (ht : 0 ≤ t) (μ q : Plane) :
    reduced s r μ q t =
      ![r.angle (track s μ q (r.clock t)),scale s r*(FreeFall.phase s μ q (r.clock t) 1)] := by
  have hb : s.Bx (r.site t (track s μ q (r.clock t)))*(tangentAt s μ q (r.clock t)).b =
      FreeFall.phase s μ q (r.clock t) 1 := (FreeFall.charges s μ _ _).2.2
  simp only [reduced,Particle.reduce,Particle.transverse,Reference.line,Function.comp_apply,
    h.width ht,mul_assoc,hb]

theorem trajectory (ht : 0 ≤ t) (μ q : Plane) :
    reduced s r μ q t = path s r μ q t := by
  have hp : Particle.Flight r.o (mark r μ) (reduced s r μ q) := by
    have he := (h.geodesic μ q).flight r.offset
    rw [h.given] at he
    exact he
  have he : reduced s r μ q 0 = inject s r μ q := by
    rw [h.reduce le_rfl,h.start,(FreeFall.launch ..).1,FreeFall.data]
    rfl
  rw [hp.eq ht,he]
  rfl

theorem normalized (ht : 0 ≤ t) (μ q : Plane) :
    path s r μ q t 0 = r.angle (track s μ q (r.clock t)) ∧
    path s r μ q t 1 = scale s r*(FreeFall.phase s μ q (r.clock t) 1) := by
  rw [← h.trajectory ht,h.reduce ht]
  exact ⟨rfl,rfl⟩

theorem velocity (ht : 0 ≤ t) (μ q : Plane) :
    u r.o r.offset (launch s r μ q) t = tangentAt s μ q (r.clock t) := by
  have he := (h.geodesic μ q).representation r.offset ht
  rw [h.given] at he
  change Particle.frameAt r.o (mark r μ) t (path s r μ q t 0) (path s r μ q t 1) = _
  rw [← h.trajectory ht]
  exact he.symm

theorem flight (μ q : Plane) :
    Particle.Flight r.o (mark r μ) (path s r μ q) := Particle.flies h.zero _ _

end Radial

end
end Tidal.Transport
