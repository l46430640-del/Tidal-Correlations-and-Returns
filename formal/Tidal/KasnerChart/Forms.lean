import Tidal.KasnerChart.Time

open Set Filter Topology Metric MeasureTheory
namespace Tidal.KasnerChart
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Homogeneous
open scoped ContDiff Classical
variable {s : Model} {t x y u α β : ℝ}
  {h : Branch s.P s.g} {r : Roots s.g α β}

/-- Two fixed combinations of the spatial forms. -/
def X (s : Model) (x : ℝ) (v : Frame.Vector) :=
  v.x+s.b 0 x*v.b+s.g.q (0,0)*(v.y+s.b 1 x*v.b)

def Y (s : Model) (a x : ℝ) (v : Frame.Vector) :=
  v.y+s.b 1 x*v.b+2*(density s.g s.A-a)*(v.b/s.K)

theorem connections (h : Branch s.P s.g) (t x : ℝ) :
    s.G (t,x)+s.g.q (0,0)*s.H (t,x) = s.b 0 x+s.g.q (0,0)*s.b 1 x ∧
    s.H (t,x)+2*density s.g t/s.K = s.b 1 x+2*density s.g s.A/s.K := by
  have hd (t : ℝ) := hasDerivAt_pi.mp (Marked.derivative s.solution s.A s.K s.b t x)
  have h₁ : ∀ t, HasDerivAt (fun t => s.G (t,x)+s.g.q (0,0)*s.H (t,x)) 0 t := by
    intro y
    apply (((hd y) 0).add (((hd y) 1).const_mul (s.g.q (0,0)))).congr_deriv
    simp only [Matrix.cons_val,h.shear_zero,neg_mul,neg_add_cancel]
  have h₂ : ∀ t, HasDerivAt (fun t => s.H (t,x)+2*density s.g t/s.K) 0 t := by
    intro y
    apply (((hd y) 1).add (((h.dn y).const_mul 2).div_const s.K)).congr_deriv
    have he : s.g.twist (y,x) = twist s.g y := by rw [World.twist,AreaWave.b,h.sheet]; rfl
    simp only [Matrix.cons_val,(uniform h y x).2.2.2.2,he,charge]
    ring
  simpa only [Model.G,Model.H,Marked.data] using And.intro
    (conserved h₁ t s.A) (conserved h₂ t s.A)

theorem fixed (h : Branch s.P s.g) (t x : ℝ) (v : Frame.Vector) :
    v.x+s.G (t,x)*v.b+s.g.q (t,x)*(v.y+s.H (t,x)*v.b) = X s x v ∧
    v.y+s.H (t,x)*v.b = Y s (density s.g t) x v := by
  obtain ⟨hg,hh⟩ := connections h t x
  rw [h.shear_zero (t,x),X,Y]
  constructor
  · linear_combination v.b * hg
  linear_combination v.b * hh

theorem width (h : Branch s.P s.g) (t x : ℝ) :
    s.Bx (t,x) = s.V (t,0)*s.D (t,0)*density s.g t/s.K := by
  have hr : 0 < Model.R (t,x) := exp_pos _
  have hk := s.positive
  have hn := s.Npos (t,x)
  have hd := s.density (t,x)
  obtain ⟨_,hv,_,he,hm⟩ := uniform h t x
  rw [hm,div_eq_iff hn.ne'] at hd
  rw [← hv,← he]
  rw [Model.N] at hd
  apply mul_left_cancel₀ hr.ne'
  rw [hd]
  ring

theorem transverse (h : Branch s.P s.g) (t x v w : ℝ) :
    (s.Bx (t,x)*v)*(s.Bx (t,x)*w) =
      s.V (t,0)^2*φ s.g t*(v/s.K)*(w/s.K) := by
  have he : s.D (t,0)^2 = 2*strength s.g t := by
    rw [Model.D,sq,← exp_add,← two_mul]
    exact charge ..
  rw [width h]
  unfold φ
  linear_combination s.V (t,0)^2*density s.g t^2*v*w/s.K^2 * he

end
end Tidal.KasnerChart
