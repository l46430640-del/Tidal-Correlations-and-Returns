import Tidal.Replica.Drift

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Axis
variable {u v θ M ρ : ℝ}

def stretch (s : Model) (r : Reference) (a t x : ℝ) (v : Frame.Vector) : Frame.Vector :=
  ⟨r.o.n t*v.o, r.first s*v.x+horizontal s r a x*(v.b/exp r.κ),
    r.second s*v.y+lateral s r a x*(v.b/exp r.κ), v.b/exp r.κ⟩

namespace Vertical
variable (h : Vertical s r a t x) (d e : Frame.Vector)
include h

theorem first :
    let w := stretch s r a t x d
    w.x+s.G (r.site t x)*w.b = r.first s*(d.x+A₁ r.o r.offset t (r.angle x)*d.b) := by
  simp only [stretch,h.fixed.1]
  unfold horizontal
  field_simp
  ring

theorem second :
    let w := stretch s r a t x d
    w.y+s.H (r.site t x)*w.b = r.second s*(d.y+A₂ r.o t*d.b) := by
  simp only [stretch,h.fixed.2]
  unfold lateral
  field_simp
  ring

theorem coframe (i : Axis) :
    r.units s*s.eval (r.site t x) (stretch s r a t x d) i =
      Frame.values r.o r.offset t (r.angle x) d i := by
  let p := r.site t x
  have hu := h.end_copy
  cases i with
  | O =>
    change r.units s*(s.N p*(r.o.n t*d.o)) = r.ell t x*d.o
    rw [← hu.lapse]
    ring
  | B =>
    rw [Model.eval,Frame.values,← mul_assoc,mul_comm (r.units s),hu.width]
    change exp r.κ*Frame.base r.o t (r.angle x)*(d.b/exp r.κ) = _
    field_simp
  | Y =>
    rw [Model.eval,Frame.values,h.second d,← hu.orbit_two]
    ring
  | X =>
    rw [Model.eval,Frame.values,h.second d,h.first d,← mul_assoc (s.g.q _),hu.shear,← hu.orbit_one]
    ring

theorem homothety :
    (r.units s)^2*s.metric (r.site t x) (stretch s r a t x d) (stretch s r a t x e) =
      Frame.metricAt r.o r.offset t (r.angle x) d e := by
  simp only [Model.metric,metricAt,Frame.inner,← h.coframe d,← h.coframe e]
  ring

end Vertical

end
end Tidal.Replica
