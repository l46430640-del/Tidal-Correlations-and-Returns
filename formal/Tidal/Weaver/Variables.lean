import Tidal.Weaver.Data

open Set Filter Topology Real
namespace Tidal.Weaver
noncomputable section
open Tidal.Domain
open scoped ContDiff Classical

/-! Normalize the two waves before diagonalization. The velocity
and gradient of A are multiplied by exp(2U). -/

variable {g : Metric} {p : Point}

namespace Metric

def m (g : Metric) (p : Point) := √(g.α p)
def Y (g : Metric) (p : Point) := exp (2*g.U p)
def D (g : Metric) (p : Point) := exp (g.β p)/p.1
def w (g : Metric) (p : Point) := -2*p.1*rad g.U p
def u (g : Metric) (p : Point) := -g.Y p*rad g.A p
def y (g : Metric) (p : Point) := 2*p.1*g.m p*ang g.U p
def z (g : Metric) (p : Point) := g.Y p*g.m p*ang g.A p

def φ (g : Metric) (p : Point) := (g.D p/g.m p)^2
def F (g : Metric) (p : Point) := 1/g.Y p
def d (g : Metric) (p : Point) := g.D p^2/2
def E (g : Metric) (p : Point) := g.w p^2+g.u p^2+g.y p^2+g.z p^2
def J (g : Metric) (p : Point) := g.w p*g.y p+g.u p*g.z p

def state (g : Metric) (p : Point) :=
  pack (g.m p) (g.φ p) (g.w p) (g.u p) (g.y p) (g.z p)
    (g.F p) (g.A p) (g.G p) (g.H p)

theorem Dpos (g : Metric) (hp : 0 < p.1) : 0 < g.D p := div_pos (exp_pos _) hp
theorem Ypos (g : Metric) (p : Point) : 0 < g.Y p := exp_pos _
theorem Dsq (g : Metric) (hp : 0 < p.1) : exp (2*g.β p) = (g.D p*p.1)^2 := by
  rw [D,div_mul_cancel₀ _ hp.ne',two_mul,exp_add,sq]

theorem Ysq (g : Metric) (p : Point) : exp (4*g.U p) = (g.Y p)^2 := by
  rw [show 4*g.U p = 2*(2*g.U p) by ring,two_mul,exp_add,sq]
  rfl
end Metric

open Tidal.Weaver.Metric

abbrev Cylinder (g : Metric) := Development L (-1) g

namespace Development
variable (s : Cylinder g)
include s

theorem mpos (hp : 0 < p.1) : 0 < g.m p :=
  sqrt_pos.mpr (s.equations hp).positive

theorem msq (hp : 0 < p.1) : g.m p^2 = g.α p :=
  sq_sqrt (s.equations hp).positive.le

theorem smooth_m (hp : 0 < p.1) : ContDiffAt ℝ ∞ g.m p :=
  (s.α.smooth hp).sqrt (s.equations hp).positive.ne'

theorem smooth_Y (hp : 0 < p.1) : ContDiffAt ℝ ∞ g.Y p :=
  (contDiffAt_const.mul (s.U.smooth hp)).exp

theorem smooth_D (hp : 0 < p.1) : ContDiffAt ℝ ∞ g.D p :=
  (s.β.smooth hp).exp.div contDiffAt_fst hp.ne'

theorem smooth_w (hp : 0 < p.1) : ContDiffAt ℝ ∞ g.w p :=
  (contDiffAt_const.mul contDiffAt_fst).mul ((s.U.partial _).smooth hp)

theorem smooth_u (hp : 0 < p.1) : ContDiffAt ℝ ∞ g.u p :=
  (s.smooth_Y hp).neg.mul ((s.A.partial _).smooth hp)

theorem smooth_y (hp : 0 < p.1) : ContDiffAt ℝ ∞ g.y p :=
  ((contDiffAt_const.mul contDiffAt_fst).mul (s.smooth_m hp)).mul ((s.U.partial _).smooth hp)

theorem smooth_z (hp : 0 < p.1) : ContDiffAt ℝ ∞ g.z p :=
  ((s.smooth_Y hp).mul (s.smooth_m hp)).mul ((s.A.partial _).smooth hp)

theorem smooth_φ (hp : 0 < p.1) : ContDiffAt ℝ ∞ g.φ p :=
  ((s.smooth_D hp).div (s.smooth_m hp) (s.mpos hp).ne').pow _

theorem smooth_F (hp : 0 < p.1) : ContDiffAt ℝ ∞ g.F p :=
  contDiffAt_const.div (s.smooth_Y hp) (g.Ypos p).ne'

theorem component (hp : 0 < p.1) (i) : ContDiffAt ℝ ∞ (fun q => g.state q i) p := by
  fin_cases i
  · exact s.smooth_m hp
  · exact s.smooth_φ hp
  · exact (s.smooth_w hp).add (s.smooth_y hp)
  · exact (s.smooth_w hp).sub (s.smooth_y hp)
  · exact (s.smooth_u hp).add (s.smooth_z hp)
  · exact (s.smooth_u hp).sub (s.smooth_z hp)
  · exact s.smooth_F hp
  · exact s.A.smooth hp
  · exact s.G.smooth hp
  · exact s.H.smooth hp

theorem periodic {r : ℝ} (hr : 0 < r) : Function.Periodic (fun x => g.state (r,x)) L := by
  intro x
  have e {f : Scalar} (hf : Regular L f) : f (r,x+L) = f (r,x) := hf.period hr x
  simp only [state,φ,D,m,w,u,y,z,F,Y,e s.α,e s.U,e s.β,e s.A,e s.G,e s.H,
    rad,ang,e (s.U.partial _),e (s.A.partial _)]

theorem positive (hp : 0 < p.1) : 0 < g.state p 0 ∧ 0 < g.state p 1 ∧ 0 < g.state p 6 :=
  ⟨s.mpos hp,sq_pos_of_pos (div_pos (g.Dpos hp) (s.mpos hp)),one_div_pos.mpr (g.Ypos p)⟩

end Development

end
end Tidal.Weaver
