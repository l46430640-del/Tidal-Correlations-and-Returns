import Tidal.Impulse.Slip
import Tidal.Impulse.Controls

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulse
noncomputable section
open scoped NNReal

open Real Turn Pilot Weighted Evolve
open scoped ContDiff ENat
variable {o : Orbit} {m : Charge} {g : Quadrature.World} {p d : Collar.Piece}
  {a b r x t u T E H S M A B P κ c θ ρ : ℝ} {k : ℕ} {f h : ℝ → ℝ}
open Landing

def common (o : Orbit) (κ t : ℝ) (m : Charge) := radius o κ t*D o t/m.twist

theorem l_eq (o : Orbit) (κ θ t : ℝ) (g : Quadrature.World) (m : Charge) :
    cut (metric g m).l (clock o κ t) = fun y =>
      common o κ t m*(exp (dd g o κ t y-fd g o κ θ t y/2)*root o κ θ t y) := by
  funext y
  have hh : √(polar o κ θ t y) = exp (log (polar o κ θ t y)/2) := by
    have hp : 0 < polar o κ θ t y := Frame.cone_pos ..
    rw [← log_sqrt hp.le,exp_log (sqrt_pos.mpr hp)]
  simp only [cut,metric,common,Pilot.weight,rad,Pilot.root,D,radius,dd,fd,original,Takeoff.circle,
    root,hh]
  simp only [polar]
  rw [show exp (g.twist (clock o κ t,y)-twist o t-
      (g.f (clock o κ t,y)- -log (Frame.cone (o.s t) (θ+exp κ*y)))/2) =
      exp (g.twist (clock o κ t,y))/exp (twist o t)*
      (exp (-(g.f (clock o κ t,y)/2))/exp (log (Frame.cone (o.s t) (θ+exp κ*y))/2)) by
        rw [← exp_sub,← exp_sub,← exp_add]; congr 1; ring,
    sub_eq_add_neg (-clock o κ t),exp_add]
  field_simp

theorem m_eq (o : Orbit) (κ θ t : ℝ) (g : Quadrature.World) (m : Charge) :
    cut (metric g m).m (clock o κ t) = fun y =>
      common o κ t m*(m.first*(exp (dd g o κ t y-fd g o κ θ t y)*cone o κ θ t y)) := by
  funext y
  have hp := Frame.cone_pos (o.s t) (θ+exp κ*y)
  simp only [cut,metric,common,Pilot.weight,rad,D,radius,dd,fd,original,Takeoff.circle,
    cone,polar,Quadrature.factor,neg_add,exp_add,exp_sub,exp_neg,exp_log hp]
  field_simp

theorem k_eq (o : Orbit) (κ t : ℝ) (g : Quadrature.World) (m : Charge) :
    cut (metric g m).k (clock o κ t) = fun y =>
      common o κ t m*(exp (dd g o κ t y)*shifted g m (clock o κ t,y)) := by
  funext y
  simp only [cut,metric,common,Pilot.weight,rad,D,radius,dd,exp_sub]
  field_simp

end
end Tidal.Impulse
