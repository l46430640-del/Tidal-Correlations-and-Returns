import Tidal.Marked.Data
import Tidal.Island.Reading

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Geometry
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Tidal.Frame
open scoped ContDiff ENat

/-- The marked spacetime with the two initial connection coefficients
given on the slice A. Its coordinate time increases towards the past. -/
structure Model where
  P : ℝ
  A : ℝ
  K : ℝ
  b : Marked.Base
  g : World
  period : 0 < P
  positive : 0 < K
  initial : Regularity.Start P b
  solution : Solution P g

namespace Model
variable (s : Model) (p : Point)

def R (p : Point) := exp (-p.1)
def U := exp (s.g.f p/2)
def V := exp (-p.1-s.g.f p/2)
def D := exp (s.g.twist p)
def N := R p*s.D p/s.K*s.V p
def Bx := s.N p/a s.g.v p
def G := Marked.gauge s.A s.K s.b s.g p 0
def H := Marked.gauge s.A s.K s.b s.g p 1
def transverse : Point := (0,a s.g.v p)
def here := Marked.here s.A s.K s.b s.g p

theorem Npos : 0 < s.N p := Marked.lapse_pos s.positive (s.here p)
theorem Bpos : 0 < s.Bx p := Marked.width_pos s.positive (s.here p)
theorem Upos : 0 < s.U p := exp_pos _
theorem Vpos : 0 < s.V p := exp_pos _
theorem Dpos : 0 < s.D p := exp_pos _

theorem area : s.U p*s.V p = R p := by
  rw [U,V,← exp_add,R]; congr 1; ring

theorem density : R p*s.Bx p/s.N p = s.g.density p :=
  (Marked.identities s.positive s.A s.b s.g p).1

theorem twist : s.K*s.N p*s.U p/R p^2 = s.D p := by
  have := s.positive
  have hr : 0 < R p := exp_pos _
  rw [N]
  field_simp
  rw [mul_assoc,mul_comm (s.V p),s.area,mul_comm]

theorem light : s.N p/s.Bx p = a s.g.v p :=
  (Marked.identities s.positive s.A s.b s.g p).2.2

theorem drive : s.D p^2/2 = d s.g.v p := by
  rw [D,sq,← exp_add,World.twist,add_halves,exp_add,exp_log (by norm_num : (0:ℝ) < 2),d]
  ring

def rates := Vacuum.form (w s.g.v p) (u s.g.v p) (y s.g.v p) (z s.g.v p) (s.D p)
def Xd (f : Scalar) := a s.g.v p * ang f p
def jet := Vacuum.full (w s.g.v p) (u s.g.v p) (y s.g.v p) (z s.g.v p) (s.D p)
  (s.Xd p (w s.g.v)) (s.Xd p (u s.g.v)) (s.Xd p (y s.g.v)) (s.Xd p (z s.g.v))

theorem reading : s.jet p = Endpoint.frame (Island.reading s.g p.1 p.2) := by
  have h := s.solution.driven
  have e (f : Scalar) (hf : ContDiff ℝ ∞ f) :
      deriv (fun x => f (p.1,x)) p.2 = ang f p := (angular (hf.differentiable (by simp) p)).deriv
  simp only [Endpoint.frame,Island.reading,Island.waves,Matrix.cons_val]
  rw [e _ (sm_w h).smooth,e _ (sm_u h).smooth,e _ (sm_y h),e _ (sm_z h)]
  rfl

theorem L : 3/4 < tr (s.rates p) := by
  simp only [tr,rates,Vacuum.form]
  nlinarith only [sq_nonneg (w s.g.v p+1),sq_nonneg (u s.g.v p),sq_nonneg (y s.g.v p),
    sq_nonneg (z s.g.v p),sq_pos_of_pos (s.Dpos p)]

theorem lateral {f : Scalar} (hf : ContDiff ℝ ∞ f) :
    Along p (s.transverse p) f (s.Xd p f) := by
  simpa only [transverse,Xd,zero_mul,zero_add] using raw (hf.differentiable (by simp) p) (s.transverse p)

theorem field : ContDiff ℝ ∞ (Marked.fields s.A s.K s.b s.g) :=
  (Marked.evolves s.solution s.initial s.A s.K).smooth

end Model

end
end Tidal.Geometry
