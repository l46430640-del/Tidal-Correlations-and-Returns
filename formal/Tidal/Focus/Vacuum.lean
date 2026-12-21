import Tidal.Focus.Rescale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

/-- A curvature identity on the two-dimensional quotient. -/
theorem curvature (s : Model) (p : Point) :
    -rad (normal s) p + normal s p * logRate s p - (normal s p)^2 +
        a s.g.v p * ang (side s) p =
      s.D p^2/2 - normal s p - ((y s.g.v p)^2+(AreaWave.z s.g.v p)^2)/2 := by
  have ht : rad (normal s) p = gamma (s.jet p).t Axis.B Axis.O Axis.B +
      logRate s p*normal s p :=
    FreeFall.rad_eq (normal s).smooth (s.time_slope p Axis.B Axis.O Axis.B)
  have hx : a s.g.v p * ang (side s) p = gamma (s.jet p).b Axis.O Axis.O Axis.B +
      side s p*side s p :=
    FreeFall.ang_eq (side s).smooth (s.side_slope p Axis.O Axis.O Axis.B)
  rw [ht,hx]
  simp only [normal,logRate,side,Model.jet,Model.rates,gamma,tr,Vacuum.form,
    Vacuum.full,Vacuum.variation]
  ring

theorem remaining {w u y z D a b : ℝ} (he : a^2+b^2 = 1) :
    let L := 1+w/2+(w^2+u^2+y^2+z^2+D^2)/4
    b^2*(D^2/2-(1-L)-(y^2+z^2)/2) -
      ((D^2/2-L)+2*(-(w*y+u*z+y)/2)*a+(1-L)*a^2)-1/2 =
      ((1+w+a*y)^2+(u+a*z)^2+(D*b)^2)/2 := by
  dsimp only
  linear_combination (D^2/2+(w/2+(w^2+u^2+y^2+z^2+D^2)/4)-
    (y^2+z^2)/2-D^2/2)*he

end
end Tidal.Focus
