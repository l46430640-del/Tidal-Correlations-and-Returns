import Tidal.FreeFall.Launch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

def transverse (s : Model) (μ : Plane) (γ : ℝ → Plane) (t : ℝ) :=
  (form s μ).speed (site γ t)*γ t 1

def sum (h : Form) (p : Point) := h.l p^2+h.m p^2+h.k p^2

theorem angular (s : Model) (p : Point) (μ : Plane) :
    let h := form s μ
    ang (sum h) p =
      2*(h.l p*ang h.l p+h.m p*ang h.m p+h.k p*ang h.k p) := by
  have hv := valid s μ
  have hd := ((((Weaver.angular (hv.l.smooth.differentiable (by simp) p)).pow 2).add
    ((Weaver.angular (hv.m.smooth.differentiable (by simp) p)).pow 2)).add
    ((Weaver.angular (hv.k.smooth.differentiable (by simp) p)).pow 2))
  have he := hd.unique (Weaver.angular
    (((hv.l.smooth.pow 2).add (hv.m.smooth.pow 2) |>.add (hv.k.smooth.pow 2)).differentiable
      (by simp) p))
  refine he.symm.trans ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rcases p with ⟨x,y⟩
  ring

theorem derivative (hf : Flight (form s μ) γ t) :
    let h := form s μ
    let p := site γ t
    HasDerivAt (transverse s μ γ)
      ((s.D p^2/2-1)*transverse s μ γ t -
      h.speed p*ang (sum h) p/(2*h.ham p (γ t 1))-s.D p*h.k p) t := by
  let h := form s μ
  let p := site γ t
  apply ((dspeed hf).mul hf.dmomentum).congr_deriv
  change (h.speed p*(s.D p^2/2-1)+h.angle p (γ t 1)*ang h.speed p)*γ t 1
    +h.speed p*h.force p (γ t 1) = _
  rw [add_mul,add_assoc,cancel]
  have hs : h.speed p*h.push p = s.D p*h.k p := by
    have he := shift s p μ
    change h.speed p*h.push p = 2*(s.D p/2)*h.k p at he
    rwa [mul_div_cancel₀ _ two_ne_zero] at he
  rw [hs,angular]
  dsimp only [transverse,h,p]
  ring

theorem clock_rate (s : Model) (μ : Plane) (γ : ℝ → Plane) (t : ℝ) :
    rate s (FreeFall.line γ) (velocity (form s μ) γ) t =
    s.N (site γ t)^2 / (form s μ).ham (site γ t) (γ t 1) := by
  change s.N (site γ t) / (_ / s.N (site γ t)) = _
  rw [div_div_eq_mul_div,sq]

end
end Tidal.FreeFall
