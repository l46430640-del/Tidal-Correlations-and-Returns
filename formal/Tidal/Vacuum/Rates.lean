import Tidal.Weaver.Areal

open Set Filter Topology Real
namespace Tidal.Vacuum
noncomputable section
open Tidal.Frame Tidal.Domain Tidal.Weaver
open scoped Classical ContDiff

/-! Work in the unit N at an arbitrary point, including transition
regions. The first two derivatives of the metric there need not
agree with those of any radial solution. -/

def form (w u y z D : ℝ) : Rates :=
  ⟨1,w/2,u/2,y/2,z/2,D/2,1+(w^2+u^2+y^2+z^2+D^2)/4,-(w*y+u*z+y)/2⟩

/-- N times the derivative of the physical rates along a scaled
frame vector; c is the derivative of log N along that vector. -/
def variation (f : Rates) (w u y z D c : ℝ) : Rates :=
  ⟨-c,w/2-c*f.w,u/2-c*f.v,y/2-c*f.g,z/2-c*f.z,D/2-c*f.p,
   f.w*w+f.v*u+f.g*y+f.z*z+f.p*D-c*f.H,
   -(f.g*w+f.w*y+f.z*u+f.v*z+y/2)-c*f.a⟩

def full (w u y z D a b c e : ℝ) : Jet :=
  let f := form w u y z D
  let h := D^2/2
  ⟨f,variation f (c+h*w+u^2-z^2) (e+h*u-(1+w)*u+y*z) (a+h*y-y)
    (b+h*z+w*z-y*u) ((1+(D^2-(w^2+u^2+y^2+z^2))/4)*D) (h-tr f),
    variation f a b c e (-(w*y+u*z)/2*D) f.a⟩

set_option maxHeartbeats 850000 in
theorem equations (w u y z D a b c e : ℝ) :
    Frame.Equations (full w u y z D a b c e) := by
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,one_pos,?_,?_⟩ <;>
    simp only [full,form,variation,tr] <;> ring

def rates (g : Weaver.Metric) (p : Point) := form (g.w p) (g.u p) (g.y p) (g.z p) (g.D p)

def jet (g : Weaver.Metric) (p : Point) :=
  full (g.w p) (g.u p) (g.y p) (g.z p) (g.D p)
    (Weaver.X g g.w p) (Weaver.X g g.u p) (Weaver.X g g.y p) (Weaver.X g g.z p)

theorem vacuum (g : Weaver.Metric) (p : Point) : Frame.Vacuum (jet g p) :=
  (equations ..).vacuum

theorem expansion (g : Weaver.Metric) {p : Point} (hp : 0 < p.1) :
    3/4 < tr (rates g p) := by
  simp only [tr,rates,form]
  nlinarith only [sq_nonneg (g.w p+1),sq_nonneg (g.u p),sq_nonneg (g.y p),
    sq_nonneg (g.z p),sq_pos_of_pos (g.Dpos hp)]

end
end Tidal.Vacuum
