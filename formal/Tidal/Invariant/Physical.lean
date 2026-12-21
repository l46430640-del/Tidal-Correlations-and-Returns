import Tidal.Invariant.Lower
import Tidal.Returns.Global
import Tidal.Precision.Power

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Invariant
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped ContDiff Classical
variable {o : Orbit} {n m p J W H E φ A B C F x y t θ : ℝ} {z : ℂ}

open Weaver Geometry Replica
variable {s : Model} {r : Reference} {e : Axis → Boost.Four} {p : Point}

def strength (s : Model) (r : Reference) := (s.K*exp (r.F/2))^4*exp r.κ^2

theorem strength_pos (s : Model) (r : Reference) : 0 < strength s r := by
  have := s.positive
  unfold strength
  positivity

theorem units (hc : Copy s r t x) :
    Model.R (r.site t x)^6*‖s.scalar (r.site t x)‖ =
      strength s r*r.o.R t^6*‖scalar r.o (t,r.angle x)‖ := by
  rw [hc.scalar,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (r.positive s).le,
    ← hc.area,strength,Reference.units]
  ring

theorem physical (hc : Copy s r t x) :
    strength s r ≤ factor r.o t*Model.R (r.site t x)^6*‖s.scalar (r.site t x)‖ := by
  rw [mul_assoc,units hc]
  linarith only [mul_le_mul_of_nonneg_left (lower hc.1 (r.angle x)) (strength_pos s r).le]

theorem observer (s : Model) (p : Point) (he : Gauge.Ortho e) :
    ‖s.scalar p‖ = ‖Matrix.trace (s.rest p e ^ 2)‖ ∧
    ‖s.scalar p‖ ≤ Optics.electric (s.rest p e) + Optics.magnetic (s.rest p e) := by
  have hh : ‖s.scalar p‖ = ‖Matrix.trace (s.rest p e ^ 2)‖ := by
    rw [s.trace_power _ he,Gauge.norm]
    rfl
  rw [Gauge.sum,hh]
  exact ⟨rfl,Precision.shadow _⟩

theorem uniform (s : Model) (r : Reference) :
    ∀ᶠ t in atTop, ∀ x, Copy s r t x →
      strength s r ≤ 64*r.o.h t^2*Model.R (r.site t x)^6*‖s.scalar (r.site t x)‖ := by
  filter_upwards [late r.o] with t ht x hc
  rw [mul_assoc,units hc]
  linarith only [mul_le_mul_of_nonneg_left (ht (r.angle x)) (strength_pos s r).le]

end
end Tidal.Invariant
