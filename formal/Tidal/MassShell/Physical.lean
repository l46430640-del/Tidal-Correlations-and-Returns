import Tidal.MassShell.Flow

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MassShell
noncomputable section
open scoped NNReal

open Weaver (Point)
open Real Geometry Replica Tidal.Frame Frame.Axis
open Pilot (Plane)
open Scattering (Space)
open Photon (alive)
open Optical (Travel)
open Transport (Radial)
open Particle (Velocity acceleration)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {a b l t T : ℝ} {z : Space}

variable {x : Input}

def rate (s : Model) (x : Input) := s.N (place x)/x.2.2.2 O

theorem positive (s : Model) (h : x ∈ regular) : 0 < rate s x :=
  div_pos (s.Npos _) h

theorem frame (s : Model) (h : x ∈ regular) (i : Axis) :
    s.eval (place x) (tangent s x) i = rate s x*x.2.2.2 i := by
  have hg : 0 < x.2.2.2 O := h
  have hu := s.Upos (place x)
  have hv := s.Vpos (place x)
  have hb := s.Bpos (place x)
  cases i <;> simp only [Model.eval,tangent,FreeFall.direction,velocity,rate,← s.light] <;>
    field_simp <;> ring

theorem metric (s : Model) (h : past a x.2.2.2) :
    s.metric (place x) (tangent s x) (tangent s x) = -(a*rate s x)^2 := by
  have hp : x ∈ regular := h.1
  have he := h.2
  unfold Frame.inner at he
  simp only [Model.metric,Frame.inner,frame s hp]
  linear_combination (rate s x)^2*he

theorem parallel (s : Model) (h : x ∈ regular) (i : Axis) :
    (field s x).2.2 i = rate s x * (-contract fun j => contract fun k =>
      s.connection (place x) j k i/s.N (place x)*x.2.2.2 j*x.2.2.2 k) := by
  have hg : 0 < x.2.2.2 O := h
  have := s.Npos (place x)
  simp only [field,rate,bend,contract,s.connection_eq,div_mul_eq_mul_div,← add_div]
  field_simp

end
end Tidal.MassShell
