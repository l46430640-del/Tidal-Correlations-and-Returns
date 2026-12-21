import Tidal.Replica.Returns
import Tidal.Circuit.Half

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

theorem Copy.nonzero (h : Copy s r t x) :
    s.scalar (r.site t x) ≠ 0 := by
  rw [h.scalar,← Complex.ofReal_pow]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 (r.positive s).ne'))
    (Circuit.regular h.1 _)

theorem Copy.tetrad_nonzero (h : Copy s r t x)
    {e : Axis → Boost.Four} (he : Gauge.Ortho e) :
    Matrix.trace (s.rest (r.site t x) e ^ 2) ≠ 0 := by
  rw [s.trace_power _ he]
  exact (map_ne_zero (Gauge.parity e)).mpr h.nonzero

theorem circuit (h : ∀ x, Copy s r t x) (hp : exp r.κ*P = 2*π) :
    Circuit.Cycle (fun x => s.scalar (r.site t x)) P
      (fun x => Circuit.angle r.o t (r.angle x)) := by
  refine ⟨(Circuit.continuous_angle (h 0).1).comp r.continuous,fun x => ?_,fun x => ?_⟩
  · rw [show r.angle (x+P) = r.angle x+2*π by rw [Reference.angle,Reference.angle,
      mul_add,hp,add_assoc],Circuit.winding]
  obtain ⟨b,hb,he⟩ := (Circuit.radial (h x).1).value (r.angle x)
  refine ⟨r.units s^4*b,mul_pos (pow_pos (r.positive s) _) hb,?_⟩
  rw [(h x).scalar,he,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]

theorem Represents.circuit (h : Represents r s.g) (hp : exp r.κ*s.P = 2*π)
    (ht : r.clock r.o.a ≤ T) :
    Circuit.Cycle (fun x => s.scalar (T,x)) s.P
      (fun x => Circuit.angle r.o (r.time T) (r.angle x)) := by
  have he := Replica.circuit (s := s) (r := r) (t := r.time T)
    (fun x => h.copy (r.time_mem T) (.of_forall fun _ => ⟨fun _ => rfl,rfl,rfl⟩)) hp
  simpa only [Reference.site,Reference.right ht] using he

end
end Tidal.Replica
