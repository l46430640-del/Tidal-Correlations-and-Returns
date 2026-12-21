import Tidal.Dilation.Shift

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Dilation
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame Quadrature
open scoped ContDiff Classical

variable {s m : Model} {a b c d k t x y : ℝ} {p : Point} {u v : Frame.Vector}

def push (s m : Model) (k x : ℝ) (v : Frame.Vector) : Frame.Vector :=
  ⟨v.o,k*v.x+offset s m k 0 x*v.b,k*v.y+offset s m k 1 x*v.b,v.b⟩

namespace Related
variable (h : Related s m k)
include h

theorem frame (p : Point) (v : Frame.Vector) (i : Axis) :
    s.eval p (push s m k p.2 v) i = k*m.eval p v i := by
  have hg : offset s m k 0 p.2 = k*m.G p-s.G p := (h.fixed 0 p).symm
  have hh : offset s m k 1 p.2 = k*m.H p-s.H p := (h.fixed 1 p).symm
  cases i
  · change s.N p*v.o = k*(m.N p*v.o)
    rw [← mul_assoc,h.lapse]
  · simp only [Model.eval,push,hg,hh,Model.U,h.same]
    ring
  · simp only [Model.eval,push,hh,Model.V,h.same]
    ring
  · change s.Bx p*v.b = k*(m.Bx p*v.b)
    rw [← mul_assoc,h.width]

theorem metric (p : Point) (u v : Frame.Vector) :
    s.metric p (push s m k p.2 u) (push s m k p.2 v) = k^2*m.metric p u v := by
  simp only [Model.metric,Frame.inner,h.frame]
  ring

end Related

theorem coframe (s : Model) (hk : 0 < k) (p : Point) (v : Frame.Vector) (i : Axis) :
    s.eval p ⟨v.o,k*v.x,k*v.y,v.b⟩ i = k*(change s hk).eval p v i := by
  simpa only [push,plain,zero_mul,add_zero] using (related s hk).frame p v i

theorem dilation (s : Model) (hk : 0 < k) (p : Point) (u v : Frame.Vector) :
    s.metric p ⟨u.o,k*u.x,k*u.y,u.b⟩ ⟨v.o,k*v.x,k*v.y,v.b⟩ =
      k^2*(change s hk).metric p u v := by
  simpa only [push,plain,zero_mul,add_zero] using (related s hk).metric p u v

end
end Tidal.Dilation
