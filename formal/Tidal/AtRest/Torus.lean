import Tidal.AtRest.Identification
import Tidal.Periods.Arrival
import Tidal.Periods.Distance

open Set Filter Topology Metric MeasureTheory
namespace Tidal.AtRest
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Transport
open Pilot (Plane)
open FreeFall (track tangentAt)
open scoped Classical
variable {s : Model} {r : Reference} {o : Orbit} {T t x y z : ℝ} {q p : Plane}
open Scattering (Space)
open Periods (Phase fullMap)

abbrev Positions (P : ℝ) := AddCircle P × Periods.Fiber
def label (P : ℝ) (y : Label) : Positions P := (y.1,Periods.orbit y.2)
def zero {P : ℝ} (u : Positions P) : Phase P := ((0,(u.1,0)),u.2)
def restore (s : Model) (r : Reference) (u : Positions s.P) :=
  Periods.mark s.P (initial s r (Function.invFun (label s.P) u))

theorem labels (s : Model) : Function.Surjective (label s.P) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  exact (Periods.circle s.P).onto.prodMap Periods.cyclic.onto

theorem image_final (s : Model) (u : Positions s.P) :
    Periods.mark s.P (final (Function.invFun (label s.P) u)) = zero u :=
  congrArg zero (Function.rightInverse_invFun (labels s) u)

variable (h : Radial s r)
include h

theorem back (hT : s.A ≤ T) (w : Space) :
    fullMap s.P (inverse s T) (Periods.mark s.P w) =
      Periods.mark s.P (inverse s T w) := by
  obtain ⟨hc,_,e,he,hi⟩ := Periods.finite h hT
  rw [← hi]
  apply e.injective
  rw [Homeomorph.apply_symm_apply,he,hc,h.inverse_right hT]

theorem last :
    TendstoUniformly (fun T u => fullMap s.P (inverse s T) (zero u)) (restore s r) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp (uniform_inverse h) ε he,
    eventually_ge_atTop s.A] with T ht hT u
  rw [← image_final s u,back h hT]
  exact (Periods.bounds s.P _ _).1.trans_lt (ht _)

theorem first :
    TendstoUniformly (fun T u => fullMap s.P (flow s T) (restore s r u)) zero atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp (uniform_forward h) ε he,
    eventually_ge_atTop s.A] with T ht hT u
  rw [restore,(Periods.finite h hT).1,← image_final s u]
  exact (Periods.bounds s.P _ _).1.trans_lt (ht _)

end
end Tidal.AtRest
