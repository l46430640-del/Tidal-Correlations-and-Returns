import Tidal.KasnerChart.Forms
import Tidal.KasnerChart.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.KasnerChart
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Homogeneous
open scoped ContDiff Classical
variable {s : Model} {t x y u α β : ℝ}
  {h : Branch s.P s.g} {r : Roots s.g α β}

/-- Decomposition by the two roots of the density equation. -/
theorem split (a b n m u v x y : ℝ) (h : b < a) :
    (u+2*(m-n)*x)*(v+2*(m-n)*y)+4*(a-n)*(n-b)*x*y =
      (a-n)/(a-b)*(u+2*(m-b)*x)*(v+2*(m-b)*y)+
      (b-n)/(b-a)*(u+2*(m-a)*x)*(v+2*(m-a)*y) := by
  rw [show (b-n)/(b-a) = (n-b)/(a-b) by rw [← neg_div_neg_eq (n-b),neg_sub,neg_sub]]
  have ha := sub_pos.mpr h
  field_simp
  ring

theorem pair (r : Roots s.g α β)
    (t x : ℝ) (v w : Frame.Vector) :
    s.V (t,0)^2*(Y s (density s.g t) x v*Y s (density s.g t) x w)+
      s.V (t,0)^2*φ s.g t*(v.b/s.K)*(w.b/s.K) =
      scale s α β t*Y s β x v*Y s β x w+scale s β α t*Y s α x v*Y s α x w := by
  rw [slope r]
  unfold Y scale
  linear_combination s.V (t,0)^2 * split α β (density s.g t) (density s.g s.A)
    (v.y+s.b 1 x*v.b) (w.y+s.b 1 x*w.b) (v.b/s.K) (w.b/s.K) r.ordered

theorem decomposition (h : Branch s.P s.g) (r : Roots s.g α β)
    (t x : ℝ) (v w : Frame.Vector) :
    s.metric (t,x) v w =
      -s.N (t,x)*v.o*(s.N (t,x)*w.o)+first s t*X s x v*X s x w+
      scale s α β t*Y s β x v*Y s β x w+scale s β α t*Y s α x v*Y s α x w := by
  obtain ⟨_,hv,hu,_⟩ := uniform h t x
  simp only [Model.metric,Frame.inner,Model.eval,hu,hv,(fixed h t x v).1,(fixed h t x w).1]
  simp only [(fixed h t x v).2,(fixed h t x w).2,transverse h,first]
  linear_combination pair r t x v w

abbrev Space := ℝ × Marked.Vector

def kasner (s : Model) (α β τ : ℝ) (v w : Space) :=
  let q := parameter s.g β
  let z := τ/remain s s.A
  (-v.1*w.1) + first s s.A*z^(2*Taub.lo q)*v.2 0*w.2 0+
    scale s α β s.A*z^(2*Taub.mid q)*v.2 1*w.2 1+
    scale s β α s.A*z^(2*Taub.hi q)*v.2 2*w.2 2

def tangent (s : Model) (α β t x : ℝ) (v : Frame.Vector) : Space :=
  (-s.N (t,x)*v.o, ![X s x v,Y s β x v,Y s α x v])

theorem metric (h : Branch s.P s.g) (r : Roots s.g α β)
    (t x : ℝ) (v w : Frame.Vector) :
    s.metric (t,x) v w =
      kasner s α β (Replica.left s x t) (tangent s α β t x v) (tangent s α β t x w) := by
  obtain ⟨hl,hm,hh⟩ := weights h r t
  rw [decomposition h r,hl,hm,hh,clock h]
  simp only [kasner,tangent,power,Matrix.cons_val]
  ring

end
end Tidal.KasnerChart
