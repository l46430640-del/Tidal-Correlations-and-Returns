import Tidal.Focus.Vacuum
import Tidal.Focus.Base

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

def shear (s : Model) (p : Point) (r v : ℝ) :=
  ((1+w s.g.v p+r*y s.g.v p)^2+(u s.g.v p+r*AreaWave.z s.g.v p)^2+(s.D p*v)^2)/2

theorem trace (s : Model) (hd : 0 < d) (A t x r v : ℝ) (he : r^2+v^2 = 1) :
    (base s A hd).remainder (field A d d (logRate s)) d t x r v =
      d^2 * shear s (point A d (t,x)) r v := by
  let p := point A d (t,x)
  unfold Strip.remainder
  change v^2*(-(field A d d (normal s)).dt (t,x)+d*normal s p*(d*logRate s p)-
    (d*normal s p)^2+d*a s.g.v p*(field A d d (side s)).dx (t,x)) -
      d*(d*logRate s p+2*(d*side s p)*r+d*normal s p*r^2)-d^2/2 = d^2 * shear s p r v
  rw [partial_t,partial_x]
  let H := s.D p^2/2-normal s p-((y s.g.v p)^2+(AreaWave.z s.g.v p)^2)/2
  have hh : v^2*H-(logRate s p+2*side s p*r+normal s p*r^2)-1/2 = shear s p r v := by
    have hi := remaining (w := w s.g.v p) (u := u s.g.v p) (y := y s.g.v p)
      (z := AreaWave.z s.g.v p) (D := s.D p) he
    simp only [H,normal,logRate,Model.rates,tr,side,Vacuum.form,shear]
    linarith only [hi]
  rw [← hh]
  dsimp only [H,p]
  linear_combination (d^2*v^2)*curvature s (point A d (t,x))

theorem strict (s : Model) (hd : 0 < d) (A t x r v : ℝ) (he : r^2+v^2 = 1)
    (hv : 0 < v) : 0 < (base s A hd).remainder (field A d d (logRate s)) d t x r v := by
  rw [trace s hd A t x r v he]
  unfold shear
  have := s.Dpos (point A d (t,x))
  positivity

end
end Tidal.Focus
