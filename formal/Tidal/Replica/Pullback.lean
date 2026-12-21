import Tidal.Replica.Reach
import Tidal.Replica.Separation
import Tidal.Panorama.Boxes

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

open Zoom (Dir partials)

theorem partials_eq {f g : ℝ → ℝ → ℝ}
    (h : ∀ u v, |u| < M → |v| < M → f u v = g u v)
    (p : List Dir) (hu : |u| < M) (hv : |v| < M) :
    partials p f u v = partials p g u v := by
  induction p generalizing u v with
  | nil => exact h u v hu hv
  | cons i p ih =>
    cases i
    · rw [partials,partials]
      exact Filter.EventuallyEq.deriv_eq (((continuous_abs.continuousAt (x := u)).eventually
        (gt_mem_nhds hu)).mono fun t ht => ih ht hv)
    rw [partials,partials]
    exact Filter.EventuallyEq.deriv_eq (((continuous_abs.continuousAt (x := v)).eventually
      (gt_mem_nhds hv)).mono fun t ht => ih hu ht)

def sectionAt (ξ η : ℝ → ℝ → ℝ) (u v : ℝ) : Event
  | O => u
  | Axis.X => ξ u v
  | Y => η u v
  | B => v

def component (s : Model) (r : Reference) (a t x : ℝ) (i j : Axis)
    (ξ η : ℝ → ℝ → ℝ) (u v : ℝ) :=
  r.rescaled s a t x i j (sectionAt ξ η u v)

namespace Inside
variable (h : Inside s r a t x (M+1))
include h

theorem derivatives (ξ η : ℝ → ℝ → ℝ) (i j : Axis) (p : List Dir)
    (hu : |u| ≤ M) (hv : |v| ≤ M) :
    partials p (component s r a t x i j ξ η) u v =
      partials p ((r.chart t x).metric i j) u v :=
  partials_eq (M := M+1) (fun u v hu hv =>
    Reference.metric h.1 (sectionAt ξ η u v) (h.2 u v hu.le hv.le).2 i j)
      p (hu.trans_lt (lt_add_one _)) (hv.trans_lt (lt_add_one _))

theorem estimate {g : Zoom.Rotation} {p : List Dir}
    (hf : Panorama.Fits (r.chart t x) g M ρ p)
    (ξ η : ℝ → ℝ → ℝ) (i j : Axis) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |partials p (component s r a t x i j ξ η) u v - partials p (g.componentAt i j) u v| ≤ ρ := by
  rw [h.derivatives ξ η i j p hu hv]
  exact hf.2 i j u hu v hv

end Inside

end
end Tidal.Replica
