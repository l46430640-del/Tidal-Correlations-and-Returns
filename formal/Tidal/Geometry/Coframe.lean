import Tidal.Geometry.Model

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Geometry
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Tidal.Frame
open scoped ContDiff ENat
namespace Model
variable (s : Model) (p : Point)

open Axis

def eval (d : Frame.Vector) : Axis → ℝ
  | O => s.N p*d.o
  | Axis.X => s.U p*(d.x+s.G p*d.b+s.g.q p*(d.y+s.H p*d.b))
  | Y => s.V p*(d.y+s.H p*d.b)
  | B => s.Bx p*d.b

def dual : Axis → Frame.Vector
  | O => ⟨1/s.N p,0,0,0⟩
  | Axis.X => ⟨0,1/s.U p,0,0⟩
  | Y => ⟨0,-s.g.q p/s.V p,1/s.V p,0⟩
  | B => ⟨0,-s.G p/s.Bx p,-s.H p/s.Bx p,1/s.Bx p⟩

def metric (v w : Frame.Vector) := Frame.inner (s.eval p v) (s.eval p w)

theorem coframe (i j : Axis) : s.eval p (s.dual p i) j = if i = j then 1 else 0 := by
  have hl := s.Npos p
  have hu := s.Upos p
  have hv := s.Vpos p
  have hb := s.Bpos p
  cases i <;> cases j <;> simp [eval,dual,hu.ne',hv.ne'] <;> field_simp <;> ring

theorem orthonormal (i j : Axis) :
    s.metric p (s.dual p i) (s.dual p j) = if i = j then Frame.sign i else 0 := by
  cases i <;> cases j <;> simp [metric,Frame.inner,s.coframe p,Frame.sign]

def project (v : Frame.Vector) : Marked.Vector := ![v.x,v.y,v.b]

theorem spatial (v w : Frame.Vector) :
    s.metric p v w = -(s.N p)^2 * v.o * w.o +
      Marked.spatialMetric s.A s.K s.b s.g (project v) (project w) p := by
  have he : Marked.Y (s.here p) = s.U p^2 := by
    change exp (s.g.f p) = exp (s.g.f p/2)^2
    rw [sq,← exp_add,add_halves]
  have hv : Marked.R (s.here p)^2/Marked.Y (s.here p) = s.V p^2 := by
    rw [he,← div_pow,show Marked.R (s.here p) = R p from rfl,← s.area p,
      mul_div_cancel_left₀ _ (s.Upos p).ne']
  change _ = _ + Marked.spatial s.K (project v) (project w) (s.here p)
  rw [Marked.spatial,hv,he]
  simp only [metric,Frame.inner,eval,Marked.first,Marked.second,project,Matrix.cons_val]
  change _ = -(s.N p)^2 * v.o * w.o +
    (s.U p^2*(v.x+s.G p*v.b+s.g.q p*(v.y+s.H p*v.b))*
        (w.x+s.G p*w.b+s.g.q p*(w.y+s.H p*w.b))+
      s.V p^2*(v.y+s.H p*v.b)*(w.y+s.H p*w.b)+s.Bx p^2*v.b*w.b)
  ring

theorem smooth_metric (v w : Frame.Vector) : ContDiff ℝ ∞ (fun q => s.metric q v w) := by
  have hs : ContDiff ℝ ∞ s.here := contDiff_id.prodMk s.field
  have hl : ContDiff ℝ ∞ s.N := (Marked.smooth_lapse s.K).comp hs
  simp_rw [spatial]
  exact ((((hl.pow 2).neg.mul contDiff_const).mul contDiff_const).add
    ((Marked.smooth_spatial s.K _ _).comp hs))

theorem periodic_metric (t x : ℝ) (v w : Frame.Vector) :
    s.metric (t,x+s.P) v w = s.metric (t,x) v w := by
  have hf := (Marked.evolves s.solution s.initial s.A s.K).period t x
  have hv : s.g.v (t,x+s.P) = s.g.v (t,x) := s.solution.driven.period t x
  have he : s.g.f (t,x+s.P) = s.g.f (t,x) := s.solution.first.loop t x
  have hq : s.g.q (t,x+s.P) = s.g.q (t,x) := s.solution.second.loop t x
  simp only [metric,Frame.inner,eval,N,R,D,V,U,World.twist,Bx,G,H,Marked.gauge,
    AreaWave.a,l,AreaWave.b,hv,he,hq,hf]


end Model

end
end Tidal.Geometry
