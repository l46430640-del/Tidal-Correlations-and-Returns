import Tidal.FreeFall.Derivatives

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

def lapse (s : Model) (p : Point) := s.D p^2/2-tr (s.rates p)

theorem time (s : Model) (p : Point) (μ : Plane) :
    let h := form s μ
    let r := s.rates p
    Along p T h.m ((lapse s p-r.w)*h.m p) ∧
    Along p T h.k ((lapse s p-(-(r.n+r.w)))*h.k p-2*r.v*h.m p) := by
  refine components μ (s.TN p) ?_ ?_ ?_
  · apply ((s.solution.height p).divConst 2).exp.eq
    rw [mul_comm]; rfl
  · apply (((Along.radius p T).neg.sub ((s.solution.height p).divConst 2)).exp).eq
    simp only [Model.rates,Vacuum.form,Model.V]
    ring
  apply (s.solution.potential p).eq
  simp only [Quadrature.flux,Model.rates,Vacuum.form]
  ring

theorem space (s : Model) (p : Point) (μ : Plane) :
    let h := form s μ
    let r := s.rates p
    Along p (s.transverse p) h.m ((r.a-r.g)*h.m p) ∧
    Along p (s.transverse p) h.k ((r.a-(-r.g))*h.k p-2*r.z*h.m p) := by
  refine components μ (s.XN p) ?_ ?_ ?_
  · apply ((s.Xf p).divConst 2).exp.eq
    rw [mul_comm]; rfl
  · apply (((Along.radius p (s.transverse p)).neg.sub ((s.Xf p).divConst 2)).exp).eq
    simp only [Model.rates,Vacuum.form,Model.V,Model.transverse]
    ring
  apply (s.Xq p).eq
  simp only [Model.rates,Vacuum.form]
  ring

theorem shift (s : Model) (p : Point) (μ : Plane) :
    let h := form s μ
    h.speed p*h.push p = 2*(s.rates p).p*h.k p := by
  let z := μ 1-μ 0*s.g.q p
  change a s.g.v p*(s.spin p*z) = 2*(s.D p/2)*(form s μ).k p
  have he : a s.g.v p*s.spin p = s.D p*(s.N p/s.V p) := by
    rw [← s.light]
    have := s.Bpos p
    have hv := s.Vpos p
    field_simp
    linarith only [congrArg (s.N p*·) (s.twist_rate p)]
  rw [← mul_assoc,he,(initial s μ p).2.2]
  dsimp only [z]
  ring

end
end Tidal.FreeFall
