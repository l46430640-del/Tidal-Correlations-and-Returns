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

theorem divide {f g : ℝ → ℝ} (hg : HasDerivAt g (a*g t) t) (hu : 0 < g t)
    (hf : HasDerivAt f b t) (he : b/g t-a*(f t/g t) = c) :
    HasDerivAt (fun x => f x/g x) c t := by
  apply (hf.div hg hu.ne').congr_deriv
  rw [← he]
  field_simp

theorem dl (hf : Flight (form s μ) γ t) :
    let p := site γ t
    let v := velocity (form s μ) γ t
    let h := form s μ
    HasDerivAt (fun u => h.l (site γ u)) ((lapse s p+v.b/v.G*(s.rates p).a)*h.l p) t := by
  simpa only [add_mul,mul_assoc,show (form s μ).l = s.N from rfl,lapse] using
    chain hf (valid s μ).l.smooth (s.TN (site γ t)) (s.XN (site γ t))

open Axis

theorem dx (hf : Flight (form s μ) γ t) :
    let p := site γ t
    let v := velocity (form s μ) γ t
    HasDerivAt (fun u => (velocity (form s μ) γ u).x)
      (acceleration (s.rates p) v X/v.G) t := by
  let p := site γ t
  let h := form s μ
  have hu := (valid s μ).positive p
  have hg : 0 < (velocity h γ t).G := (unit hu (γ t 1)).1
  refine divide (dl hf) hu
    (chain hf (valid s μ).m.smooth (time s p μ).1 (space s p μ).1) ?_
  rw [Particle.accel_x]
  change _ - _ * ((form s μ).m _ / (form s μ).l _) =
    -(_+_) * ((form s μ).m _ / (form s μ).l _) / _
  dsimp only [p,h] at hu hg ⊢
  field_simp
  ring

theorem dy (hf : Flight (form s μ) γ t) :
    let p := site γ t
    let v := velocity (form s μ) γ t
    HasDerivAt (fun u => (velocity (form s μ) γ u).y)
      (acceleration (s.rates p) v Y/v.G) t := by
  let p := site γ t
  let h := form s μ
  have hu := (valid s μ).positive p
  have hg : 0 < (velocity h γ t).G := (unit hu (γ t 1)).1
  refine divide (dl hf) hu
    (chain hf (valid s μ).k.smooth (time s p μ).2 (space s p μ).2) ?_
  rw [Particle.accel_y]
  change _ - _ * ((form s μ).k _ / (form s μ).l _) =
    (_ * ((form s μ).k _ / (form s μ).l _) - _ * ((form s μ).m _ / (form s μ).l _)) / _
  dsimp only [p,h] at hu hg ⊢
  field_simp
  ring

end
end Tidal.FreeFall
