import Tidal.Replica.Regular
import Tidal.Replica.Local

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

abbrev Event := Axis → ℝ

def land (s : Model) (r : Reference) (a : ℝ) (v : Event) : Event
  | O => r.clock (v O)
  | Axis.X => r.first s*v Axis.X + antiderivative (horizontal s r a) (r.label (v B))
  | Y => r.second s*v Y + antiderivative (lateral s r a) (r.label (v B))
  | B => r.label (v B)

def lift (s : Model) (r : Reference) (a : ℝ) (p : Event) : Event
  | O => r.time (p O)
  | Axis.X => (p Axis.X-antiderivative (horizontal s r a) (p B))/r.first s
  | Y => (p Y-antiderivative (lateral s r a) (p B))/r.second s
  | B => r.angle (p B)

variable (s) {p q : Event}

theorem lift_land (a : ℝ) (hv : r.o.a ≤ p O) :
    lift s r a (land s r a p) = p := by
  funext i
  cases i <;> simp [land,lift,Reference.left hv,(r.first_pos s).ne',(r.second_pos s).ne']

theorem land_lift (a : ℝ) (hv : r.clock r.o.a ≤ p O) :
    land s r a (lift s r a p) = p := by
  funext i
  cases i <;> simp [land,lift,Reference.right hv,mul_div_cancel₀ _ (r.first_pos s).ne',
    mul_div_cancel₀ _ (r.second_pos s).ne']

theorem smooth_land (a : ℝ) (hv : r.o.a < p O) :
    ContDiffAt ℝ ∞ (land s r a) p := by
  have hc := Reference.smooth_clock hv
  have hu := antiderivative_smooth (smooth_horizontal s r a)
  have hw := antiderivative_smooth (smooth_lateral s r a)
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | O => exact hc.comp p (contDiff_apply ℝ ℝ O).contDiffAt
  | _ => simp only [land,Reference.label]; fun_prop

theorem smooth_lift (a : ℝ) (hv : r.clock r.o.a < p O) :
    ContDiffAt ℝ ∞ (lift s r a) p := by
  have hc := Reference.smooth_time hv
  have hu := antiderivative_smooth (smooth_horizontal s r a)
  have hw := antiderivative_smooth (smooth_lateral s r a)
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | O => exact hc.comp p (contDiff_apply ℝ ℝ O).contDiffAt
  | _ => simp only [lift,Reference.angle]; fun_prop

end
end Tidal.Replica
