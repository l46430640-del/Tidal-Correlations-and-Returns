import Tidal.Replica.Tangent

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

namespace Reference

variable (s) (a x) {p : Event}

theorem recover (ht : r.o.a ≤ t) (hv : r.o.a ≤ (r.chart t x).clock (p O)) :
    r.coordinates s a t x (r.position s a t x p) = p := by
  have he : r.o.a ≤ (r.chart t x).place p O := hv
  rw [coordinates,position,lift_land s a he]
  exact ((r.chart t x).coordinates ht).1 p

theorem locate (ht : r.o.a ≤ t) (hv : r.clock r.o.a ≤ p O) :
    r.position s a t x (r.coordinates s a t x p) = p := by
  rw [position,coordinates,((r.chart t x).coordinates ht).2 _,land_lift s a hv]

theorem smooth_position (hv : r.o.a < (r.chart t x).clock (p O)) :
    ContDiffAt ℝ ∞ (r.position s a t x) p :=
  (smooth_land (r := r) (p := (r.chart t x).place p) s a hv).comp p
    (r.chart t x).smooth.1.contDiffAt

theorem smooth_coordinates (t : ℝ) (hv : r.clock r.o.a < p O) :
    ContDiffAt ℝ ∞ (r.coordinates s a t x) p :=
  (r.chart t x).smooth.2.contDiffAt.comp p (smooth_lift s a hv)

end Reference

end
end Tidal.Replica
