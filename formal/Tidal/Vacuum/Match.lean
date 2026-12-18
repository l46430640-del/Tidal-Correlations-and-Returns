import Tidal.Vacuum.Launch

open Set Filter Topology Real
namespace Tidal.Vacuum
noncomputable section
open Tidal.Frame Tidal.Domain Tidal.Weaver
open scoped Classical ContDiff

/-! Matching the physical, unscaled connection in local and global
coordinates. Both are reconstructed from the ten variables of the
diagonal equations. -/

open Turn
variable {g : Weaver.Metric} {o : Orbit} {c t x : ℝ}

def scale (n : ℝ) (b : Rates) : Rates :=
  ⟨n*b.n,n*b.w,n*b.v,n*b.g,n*b.z,n*b.p,n*b.H,n*b.a⟩

theorem scale_connection (n : ℝ) (b : Rates) (i j k : Axis) :
    gamma (scale n b) i j k = n*gamma b i j k := by
  cases i <;> cases j <;> cases k <;> simp [gamma,scale,tr] <;> ring

theorem normalized {p : Point} {a b : Rates} {φ f q u v : ℝ}
    (s : Cylinder g) (hp : 0 < p.1) (hn : 0 < b.n) (he : Constraints b a)
    (hb : √φ = 2*b.p) (h : g.state p = encode b φ f q u v) :
    scale b.n (rates g p) = b := by
  have h₁ : g.m p = 1/b.n := congrFun h 0
  have h₂ : (g.D p/g.m p)^2 = φ := congrFun h 1
  rw [← h₂,sqrt_sq (div_pos (g.Dpos hp) (s.mpos hp)).le,h₁] at hb
  have hd : g.D p = 2*b.p/b.n := by field_simp at hb ⊢; linarith only [hb]
  have ha := congrFun h 2
  have ha' := congrFun h 3
  have hc := congrFun h 4
  have hc' := congrFun h 5
  simp only [Weaver.Metric.state,pack,encode,Matrix.cons_val] at ha ha' hc hc'
  have hw : g.w p = 2*b.w/b.n := by linarith only [ha,ha']
  have hy : g.y p = 2*b.g/b.n := by linarith only [ha,ha']
  have hu : g.u p = 2*b.v/b.n := by linarith only [hc,hc']
  have hz : g.z p = 2*b.z/b.n := by linarith only [hc,hc']
  suffices h : scale b.n (rates g p) =
      ⟨b.n,b.w,b.v,b.g,b.z,b.p,b.H,b.a⟩ from h
  simp only [rates,form,scale,hw,hy,hu,hz,hd]
  congr 1 <;> field_simp <;> linarith only [he.energy,he.momentum]

def site (o : Orbit) (t x : ℝ) : Point := (o.R t,x)
def Match (g : Weaver.Metric) (o : Orbit) (c t x : ℝ) :=
  g.state (site o t x) = radial o c (t,x)

namespace Match

variable (h : Match g o c t x) (s : Cylinder g) (ht : o.a ≤ t)
include h

theorem density : g.m (site o t x) = 1/o.n t := congrFun h 0

include s ht

theorem coframe (d : Frame.Vector) (hd : d.o = o.n t) :
    eval g (site o t x) d = values o c t x (inLambda d) := by
  rw [← values_eq s (show 0 < (site o t x).1 from o.rpos ht),h]
  exact in_frame ht x c d hd

theorem lapse_eq : N g (site o t x)*o.n t = lapse o t x := by
  simpa only [eval,values,inLambda,mul_one] using
    congrFun (h.coframe s ht ⟨o.n t,0,0,0⟩ rfl) Axis.O

theorem rates_eq : scale (o.n t) (rates g (site o t x)) = (pose o t x).rates :=
  normalized s (o.rpos ht) (o.npos ht) (Polar.constraints (pose_valid ht x))
    (by simp only [pose,Polar.jet,Polar.rates]; ring) h

theorem gamma_eq (i j k : Axis) :
    gamma (pose o t x).rates i j k = o.n t*gamma (rates g (site o t x)) i j k := by
  rw [← h.rates_eq s ht,scale_connection]

theorem coeff (i j k : Axis) :
    gamma (rates g (site o t x)) i j k/N g (site o t x) =
    gamma (pose o t x).rates i j k/lapse o t x := by
  rw [h.gamma_eq s ht,← h.lapse_eq s ht]
  have := o.npos ht
  field_simp

end Match

end
end Tidal.Vacuum
