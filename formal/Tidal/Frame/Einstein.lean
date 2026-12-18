import Tidal.Frame.Connection

open Set Filter Topology Real
namespace Tidal.Frame
noncomputable section
open Turn
open scoped Classical

/-! Raychaudhuri is the derivative of the Hamiltonian constraint
plus the spatial derivative of the momentum constraint. This
verification uses the four-dimensional Ricci tensor, not a
pre-assumed reduction of the vacuum equations. -/

open Axis

structure Constraints (u b : Rates) : Prop where
  energy : u.n*(u.H-u.n) = u.w^2+u.v^2+u.g^2+u.z^2+u.p^2
  momentum : u.n*(u.a+u.g) = -2*(u.w*u.g+u.v*u.z)
  density : b.n = -u.a*u.n
  twist : b.p = u.g*u.p

structure Evolution (u t b : Rates) : Prop where
  n : t.n = tr u*u.n-2*u.p^2
  w : t.w = b.g+u.a*u.g+2*(u.v^2-u.z^2)+tr u*u.w
  v : t.v = b.z+u.a*u.z+(tr u-u.n-2*u.w)*u.v+2*u.g*u.z
  g : t.g = b.w+u.a*u.w+(tr u-u.n)*u.g
  z : t.z = b.v+u.a*u.v+(2*u.w+tr u)*u.z-2*u.g*u.v
  p : t.p = u.p*(2*u.n+u.w)

structure Equations (d : Jet) : Prop extends Constraints d.u d.b, Evolution d.u d.t d.b where
  pos : 0 < d.u.n
  time : d.u.n*d.t.H = (2*d.u.n-d.u.H)*d.t.n +
    2*(d.u.w*d.t.w+d.u.v*d.t.v+d.u.g*d.t.g+d.u.z*d.t.z+d.u.p*d.t.p)
  space : d.u.n*(d.b.a+d.b.g) = -(d.u.a+d.u.g)*d.b.n -
    2*(d.b.w*d.u.g+d.u.w*d.b.g+d.b.v*d.u.z+d.u.v*d.b.z)

def Ray (u t b : Rates) :=
  t.H+b.a+b.g = u.H*tr u - u.a*(u.a+u.g) - 2*(u.g^2+u.v^2)

/-- In area coordinates this is n R / 2 times the x derivative of
the polarization flux w y + u z in the paper. -/
def flux (u b : Rates) :=
  2*((b.w+u.a*u.w)*u.g + u.w*(b.g+u.a*u.g) +
     (b.v+u.a*u.v)*u.z + u.v*(b.z+u.a*u.z))

theorem Equations.balance {d : Jet} (h : Equations d) :
    d.u.n*(d.t.H-d.u.H*tr d.u+2*(d.u.g^2+d.u.v^2)) = flux d.u d.b := by
  have hh := h.time
  rw [h.n,h.w,h.v,h.g,h.z,h.p] at hh
  unfold flux
  unfold tr at hh ⊢
  linear_combination hh - 2*(d.u.H+d.u.w)*h.energy

theorem Equations.ray {d : Jet} (h : Equations d) : Ray d.u d.t d.b := by
  have hm := h.space
  rw [h.density] at hm
  have hb := h.balance
  unfold flux at hb
  unfold Ray
  apply mul_left_cancel₀ h.pos.ne'
  linear_combination hb + hm + 2*d.u.a*h.momentum

theorem residual {u t b : Rates} (h : Constraints u b) (f : Evolution u t b) (i j : Axis) :
    let Δ := t.H+b.a+b.g-u.H*tr u+u.a*(u.a+u.g)+2*(u.g^2+u.v^2)
    ricci ⟨u,t,b⟩ i j = if i = O ∧ j = O then Δ else if i = B ∧ j = B then -Δ else 0 := by
  cases i <;> cases j <;>
    simp [ricci,contract,curvature,derivative,gamma,bracket,h.density,h.twist,
      f.n,f.w,f.v,f.p,tr] <;>
    linarith only [h.energy,h.momentum]

theorem contracted {u t b : Rates} (h : Constraints u b) (f : Evolution u t b) (r : Ray u t b) :
    Vacuum ⟨u,t,b⟩ := by
  intro i j
  have he : t.H+b.a+b.g-u.H*tr u+u.a*(u.a+u.g)+2*(u.g^2+u.v^2) = 0 := by
    unfold Ray at r
    linarith only [r]
  simp only [residual h f,he,neg_zero,ite_self]

theorem Equations.vacuum {d : Jet} (h : Equations d) : Vacuum d :=
  contracted h.toConstraints h.toEvolution h.ray

/-- Normal Einstein equations on a single slice. They contain no
time derivatives, so they apply directly to spliced Cauchy data. -/
theorem Constraints.normal {u b : Rates} (h : Constraints u b) (t : Rates) :
    let d : Jet := ⟨u,t,b⟩
    ricci d O O + ricci d X X + ricci d Y Y + ricci d B B = 0 ∧
    ricci d O X = 0 ∧ ricci d O Y = 0 ∧ ricci d O B = 0 ∧
    ricci d X O = 0 ∧ ricci d Y O = 0 ∧ ricci d B O = 0 := by
  simp [ricci,contract,curvature,derivative,gamma,bracket,h.density,h.twist,tr]
  all_goals repeat' apply And.intro
  all_goals linarith only [h.energy,h.momentum]

end
end Tidal.Frame
