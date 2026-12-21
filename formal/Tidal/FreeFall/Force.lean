import Tidal.FreeFall.Chain
import Tidal.FreeFall.Coefficients

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

theorem cancel (h : Form) (p : Point) (ρ : ℝ) :
    h.angle p ρ*ang h.speed p*ρ+h.speed p*h.force p ρ =
      -(h.l p*(h.speed p*ang h.l p)+h.m p*(h.speed p*ang h.m p)+
      h.k p*(h.speed p*ang h.k p))/h.ham p ρ - h.speed p*h.push p := by
  rw [Form.angle,Form.force,Form.slope]
  ring

theorem impulse (s : Model) (p : Point) (μ : Plane) (ρ : ℝ) :
    let h := form s μ
    let r := s.rates p
    let u := shell h p ρ
    h.angle p ρ*ang h.speed p*ρ+h.speed p*h.force p ρ =
      h.l p * (-(r.a*(1+u.x^2+u.y^2)-r.g*(u.x^2-u.y^2)-2*u.x*u.y*r.z)/u.G
        -2*r.p*u.y) := by
  have hv := valid s μ
  have hm := ang_eq hv.m.smooth (space s p μ).1
  have hk := ang_eq hv.k.smooth (space s p μ).2
  have hl : (form s μ).speed p*ang (form s μ).l p =
      (s.rates p).a*(form s μ).l p := ang_eq hv.l.smooth (s.XN p)
  have hi := shift s p μ
  change (form s μ).speed p * _ = _ at hm hk
  dsimp only [shell]
  rw [cancel,hm,hk,hl,hi]
  have hu := hv.positive p
  have hh := Form.ham_pos hu ρ
  field_simp
  ring

end
end Tidal.FreeFall
