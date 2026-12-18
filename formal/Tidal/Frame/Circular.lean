import Tidal.Frame.Tides

open Set Filter Topology Real
namespace Tidal.Frame
noncomputable section
open Turn
open scoped Classical

/-! A rotating target geodesic. C = R cosh s, J = R sinh s,
P = s', D = sqrt(phi); h and zeta are the unit pair in the
physical polarization plane. The wave number is absorbed in R. -/

structure Polar where
  n : ℝ
  H : ℝ
  D : ℝ
  P : ℝ
  J : ℝ
  C : ℝ
  h : ℝ
  ζ : ℝ

namespace Polar

def valid (r : Polar) :=
  0 < r.n ∧ 4*r.n*(r.H-r.n) = r.P^2+r.J^2+r.D^2 ∧ r.h^2+r.ζ^2 = 1

def bend (r : Polar) := r.C-r.h*r.J

def rates (r : Polar) : Rates :=
  ⟨r.n,-r.P*r.h/2,-r.J*r.h/2,-r.J*r.ζ/2,r.P*r.ζ/2,r.D/2,r.H,r.J*r.ζ/2⟩

/-- Derivative in the radial parameter, before changing units. -/
def flow (r : Polar) : Polar :=
  ⟨-r.D^2/2,-r.J^2/2,r.D*(2*r.n-r.H),-r.J*r.C,r.P*r.C-r.n*r.J,r.P*r.J-r.n*r.C,
    r.P*r.ζ^2,-r.P*r.ζ*r.h⟩

/-- R times the angle derivative. -/
def turn (r : Polar) : Polar :=
  ⟨0,0,0,0,0,0,r.bend*r.ζ,-r.bend*r.h⟩

/-- Derivatives of the scaled connection rates, including the
logarithmic derivative m of the unit ell. -/
def diff (r f : Polar) (m : ℝ) : Rates :=
  ⟨f.n-m*r.n,
   -(f.P*r.h+r.P*f.h)/2-m*r.rates.w,
   -(f.J*r.h+r.J*f.h)/2-m*r.rates.v,
   -(f.J*r.ζ+r.J*f.ζ)/2-m*r.rates.g,
   (f.P*r.ζ+r.P*f.ζ)/2-m*r.rates.z,
   f.D/2-m*r.rates.p,
   f.H-m*r.H,
   (f.J*r.ζ+r.J*f.ζ)/2-m*r.rates.a⟩

def jet (r : Polar) : Jet :=
  ⟨r.rates,r.diff r.flow (-(tr r.rates)),r.diff r.turn r.rates.a⟩

variable {r : Polar}

theorem constraints (hr : r.valid) : Constraints r.jet.u r.jet.b := by
  obtain ⟨_,h1,h2⟩ := hr
  constructor <;> simp [jet,diff,rates,turn]
  · linear_combination h1/4 - (r.J^2+r.P^2)*h2/4
  all_goals ring

theorem evolution (r : Polar) : Evolution r.jet.u r.jet.t r.jet.b := by
  constructor <;> simp [jet,diff,rates,tr,turn,bend,flow] <;> ring
theorem equations (hr : r.valid) : Equations r.jet := by
  refine ⟨constraints hr,evolution r,hr.1,?_,?_⟩
  · obtain ⟨_,h1,h2⟩ := hr
    simp [jet,diff,rates,flow,tr]
    linear_combination (2*r.H-r.P*r.h)*h1/4 -
      ((r.H-r.P*r.h/2)*(r.J^2+r.P^2)-r.n*r.J^2)*h2/2
  simp [jet,diff,rates,turn]
  ring

theorem vacuum (hr : r.valid) : Vacuum r.jet := (equations hr).vacuum

theorem tides (hr : r.valid) (i j : Fin 3) :
    Weyl r.jet i j = (W r.rates r.jet.b).entry i j := (equations hr).weyl i j

end Polar

end
end Tidal.Frame
