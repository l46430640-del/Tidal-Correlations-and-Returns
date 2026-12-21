import Tidal.FreeFall.Orbit
import Tidal.FreeFall.Force

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

open Axis

def kick (r : Frame.Rates) (v : Velocity) :=
  -(r.a*(1+v.x^2+v.y^2)-r.g*(v.x^2-v.y^2)-2*v.x*v.y*r.z)/v.G - 2*r.p*v.y

theorem update {v : Velocity} (hv : v.unit) (r : Frame.Rates) (d : ℝ) :
    (d-r.n)*v.b+kick r v-(d-tr r+v.b/v.G*r.a)*v.b = acceleration r v B/v.G := by
  rw [kick,Particle.accel_b]
  have := hv.1
  field_simp
  linear_combination r.a * hv.2

theorem dspeed (hf : Flight (form s μ) γ t) :
    let p := site γ t
    let h := form s μ
    HasDerivAt (fun u => h.speed (site γ u))
      (h.speed p*(s.D p^2/2-1)+h.angle p (γ t 1)*ang h.speed p) t := by
  apply (Weaver.motion ((valid s μ).speed.smooth.differentiable (by simp) (site γ t))
    (hasDerivAt_id' t) hf.dposition rfl).congr_deriv
  have he := rad_eq (valid s μ).speed.smooth (Ta s.solution.driven (site γ t))
  rw [one_mul,he,s.drive]
  rfl

theorem db (hf : Flight (form s μ) γ t) :
    let p := site γ t
    let v := velocity (form s μ) γ t
    HasDerivAt (fun u => (velocity (form s μ) γ u).b)
      (acceleration (s.rates p) v B/v.G) t := by
  let p := site γ t
  let h := form s μ
  let v := velocity h γ t
  have hu := (valid s μ).positive p
  refine divide (dl hf) hu ((dspeed hf).mul hf.dmomentum) ?_
  have hv : v.unit := unit hu (γ t 1)
  change ((h.speed p*(s.D p^2/2-1)+h.angle p (γ t 1)*ang h.speed p)*(γ t 1)
    +h.speed p*h.force p (γ t 1))/h.l p - (lapse s p+v.b/v.G*(s.rates p).a)*v.b = _
  rw [add_mul,add_assoc,impulse s p μ,← update hv _ (s.D p^2/2)]
  change (h.speed p*_*_+h.l p*kick (s.rates p) v)/h.l p-_ =
    (_-1)*v.b+kick (s.rates p) v-_
  rw [add_div,mul_div_cancel_left₀ _ hu.ne']
  congr 2
  change _ = _ * (h.speed p*(γ t 1)/h.l p)
  ring

end
end Tidal.FreeFall
