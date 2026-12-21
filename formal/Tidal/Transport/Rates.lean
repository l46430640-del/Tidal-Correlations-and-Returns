import Tidal.Transport.Launch
import Tidal.Transport.Gauge
import Tidal.FreeFall.Lift
import Tidal.FreeFall.Clocks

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

variable {g : FinalGauge r.o r.offset} {a l : ℝ}



def vector (s : Model) (μ q : Plane) := FreeFall.tangent s (track s μ q) (tangentAt s μ q)

def elapsed (s : Model) (μ q : Plane) := FreeFall.elapsed s (track s μ q) (tangentAt s μ q)

def component (s : Model) (μ q : Plane) (i : Fin 2) (T : ℝ) :=
  ![(vector s μ q T).x,(vector s μ q T).y] i

def orbit (s : Model) (μ q : Plane) (i : Fin 2) := primitive s.A (component s μ q i)

theorem dorbit (hT : s.A ≤ T) (μ q : Plane) (i : Fin 2) :
    HasDerivAt (orbit s μ q i) (component s μ q i T) T := by
  apply primitive_deriv _ hT
  intro t ht
  have h := (FreeFall.free s μ q t ht).components
  fin_cases i
  · exact h.1.continuousWithinAt
  exact h.2.continuousWithinAt

namespace Radial
variable (h : Radial s r)
include h

theorem motion (ht : 0 ≤ t) (μ q : Plane) :
    HasDerivAt (track s μ q) (vector s μ q (r.clock t)).b (r.clock t) :=
  (FreeFall.free s μ q _ (h.after ht)).2.1

theorem speed (ht : 0 ≤ t) (μ q : Plane) :
    Particle.rate r.o (fun t => path s r μ q t 0) (u r.o r.offset (launch s r μ q)) t =
      factor s r*(FreeFall.rate s (track s μ q) (tangentAt s μ q) (r.clock t)*r.o.n t) ∧
    Particle.angleRate r.o (fun t => path s r μ q t 0) (u r.o r.offset (launch s r μ q)) t =
      exp r.κ*((vector s μ q (r.clock t)).b*r.o.n t) := by
  constructor
  · have he := (h.copy ht (track s μ q (r.clock t))).lapse
    rw [h.units] at he
    rw [Particle.rate,h.velocity ht,(h.normalized ht _ _).1]
    change r.ell t _ / _ = _
    rw [← he,FreeFall.rate,Reference.site]
    ring
  have he := (h.geodesic μ q).dangle ht
  have hf := he.unique ((r.angle_diff _).comp t
    ((h.motion ht μ q).comp t (Reference.clock_diff (h.zero.le.trans ht))))
  rw [Particle.angleRate,Particle.rate,h.velocity ht,(h.normalized ht _ _).1]
  exact hf

theorem rates (ht : 0 ≤ t) (μ q : Plane) :
    let p := path s r μ q
    let v := u r.o r.offset (launch s r μ q)
    let x := track s μ q (r.clock t)
    let w := vector s μ q (r.clock t)
    Particle.firstRate r.o r.offset (fun t => p t 0) v t =
      factor s r*(w.x*r.o.n t + s.b 0 x*(w.b*r.o.n t)) ∧
    Particle.secondRate r.o (fun t => p t 0) v t =
      scale s r*(w.y*r.o.n t + s.b 1 x*(w.b*r.o.n t)) := by
  let x := track s μ q (r.clock t)
  obtain ⟨hu,hv,hq⟩ := h.potentials ht x
  obtain ⟨hg,hh⟩ := h.connection ht x
  obtain ⟨he,hf⟩ := h.speed ht μ q
  simp only [Reference.site,x] at hu hv hq hg hh
  have := s.positive
  have := s.Vpos (r.clock t,x)
  simp only [Particle.firstRate,Particle.secondRate,he,hf,h.velocity ht,(h.normalized ht μ q).1,
    hu,hv,hq,vector,FreeFall.tangent,FreeFall.direction,FreeFall.rate,hg,hh,factor,scale]
  constructor <;> field_simp <;> ring

end Radial

end
end Tidal.Transport
