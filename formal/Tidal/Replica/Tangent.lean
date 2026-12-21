import Tidal.Replica.Placement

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

open Zoom.Chart (unpack)
variable {γ : ℝ → Event} {w : Frame.Vector}

theorem tangent (s : Model) (a : ℝ) (ht : r.o.a ≤ γ t O)
    (h : ∀ i, HasDerivAt (fun u => γ u i) (unpack w i) t) (i : Axis) :
    HasDerivAt (fun u => land s r a (γ u) i)
      (unpack (stretch s r a (γ t O) (r.label (γ t B)) w) i) t := by
  have hb : HasDerivAt (fun u => r.label (γ u B)) (w.b/exp r.κ) t :=
    ((h B).sub_const r.θ).div_const _
  cases i with
  | O => exact (Reference.clock_diff ht).comp t (h O)
  | B => exact hb
  | X =>
    exact ((h Axis.X).const_mul (r.first s)).add
      ((antiderivative_diff (smooth_horizontal s r a) _).comp t hb)
  | Y =>
    exact ((h Y).const_mul (r.second s)).add
      ((antiderivative_diff (smooth_lateral s r a) _).comp t hb)

namespace Reference
variable (r : Reference) (s : Model) (a t x : ℝ)

def chart := Zoom.Chart.mk r.o r.offset t (r.angle x)
def position (p : Event) := land s r a ((r.chart t x).place p)
def coordinates (p : Event) := (r.chart t x).reverse (lift s r a p)
def siteOf (q : Event) : Weaver.Point := (q O,q B)
def basis (p : Event) (i : Axis) :=
  let d := r.chart t x
  stretch s r a (d.clock (p O)) (r.label (d.angle (p B))) (d.velocity p i)

theorem origin :
    siteOf (r.position s a t x 0) = r.site t x := by
  simp [siteOf,position,land,Zoom.Chart.place,Reference.site,chart]

theorem jacobian (p : Event) (ht : r.o.a ≤ (r.chart t x).clock (p O)) (i j : Axis) :
    HasDerivAt (fun u => r.position s a t x (Zoom.Chart.step p i u) j)
      (unpack (r.basis s a t x p i) j) 0 := by
  let d := r.chart t x
  have he : Zoom.Chart.step p i 0 = p := by ext; simp [Zoom.Chart.step]
  have hu : r.o.a ≤ d.place (Zoom.Chart.step p i 0) O := by rw [he]; exact ht
  have hh := tangent (r := r) (γ := fun u => d.place (Zoom.Chart.step p i u))
    (w := d.velocity p i) s a hu (d.jacobian p i) j
  rw [he] at hh
  exact hh

end Reference

end
end Tidal.Replica
