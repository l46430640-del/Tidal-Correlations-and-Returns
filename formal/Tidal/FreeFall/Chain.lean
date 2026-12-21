import Tidal.FreeFall.Shell

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

theorem rad_eq (hf : ContDiff ℝ ∞ F) (ht : Along p T F a) :
    Weaver.rad F p = a := by
  simpa only [T,one_mul,zero_mul,add_zero] using
    (raw (hf.differentiable (by simp) p) T).unique ht

theorem ang_eq (hf : ContDiff ℝ ∞ F) (hx : Along p (s.transverse p) F a) :
    AreaWave.a s.g.v p*ang F p = a := (s.lateral p hf).unique hx

theorem chain (hγ : Flight (form s μ) γ t)
    (hf : ContDiff ℝ ∞ F) (ht : Along (site γ t) T F a)
    (hx : Along (site γ t) (s.transverse (site γ t)) F b) :
    let v := velocity (form s μ) γ t
    HasDerivAt (fun u => F (site γ u)) (a+v.b/v.G*b) t := by
  apply (Weaver.motion (hf.differentiable (by simp) (site γ t)) (hasDerivAt_id' t)
    hγ.dposition rfl).congr_deriv
  rw [one_mul,rad_eq hf ht,← ang_eq hf hx]
  change _ + (form s μ).angle (site γ t) (γ t 1) * _ = _
  rw [angle ((valid s μ).positive _)]
  show _ + (form s μ).speed _ * _ * _ = _ + _ * ((form s μ).speed _ * _)
  unfold velocity
  ring

end
end Tidal.FreeFall
