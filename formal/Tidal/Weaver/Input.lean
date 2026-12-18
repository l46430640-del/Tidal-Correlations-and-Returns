import Tidal.Weaver.Partial

open Set Filter Topology Real
namespace Tidal.Weaver
noncomputable section
open Tidal.Domain
open scoped ContDiff Classical

/-! Isenberg and Weaver, gr-qc/0304019, Sec. 2 and Proposition 2.
One circuit in the published angular coordinate has length 1.
The existence statement below uses K = 1. -/

def h (r U α Ur Ux Ar Ax : ℝ) :=
  Ur^2/√α + √α*Ux^2 + exp (4*U)/(4*r^2)*(Ar^2/√α + √α*Ax^2)

structure Data where
  U : ℝ → ℝ
  A : ℝ → ℝ
  α : ℝ → ℝ
  β : ℝ → ℝ
  G : ℝ → ℝ
  H : ℝ → ℝ
  Ur : ℝ → ℝ
  Ar : ℝ → ℝ

def Data.energy (d : Data) (r x : ℝ) :=
  h r (d.U x) (d.α x) (d.Ur x) (deriv d.U x) (d.Ar x) (deriv d.A x)

def periodic (f : ℝ → ℝ) := ContDiff ℝ ∞ f ∧ Function.Periodic f 1

structure Admissible (r : ℝ) (d : Data) : Prop where
  radius : 0 < r
  lapse : ∀ x, 0 < d.α x
  U : periodic d.U
  A : periodic d.A
  α : periodic d.α
  β : periodic d.β
  G : periodic d.G
  H : periodic d.H
  Ur : periodic d.Ur
  Ar : periodic d.Ar
  constraint : ∀ x, deriv d.β x = 2*r*(d.Ur x*deriv d.U x +
    exp (4*d.U x)/(4*r^2)*d.Ar x*deriv d.A x)
  energy : ∃ a : ℝ, 0 < ∫ x in Icc a (a+1), d.energy r x

structure Metric where
  U : Scalar
  A : Scalar
  α : Scalar
  β : Scalar
  G : Scalar
  H : Scalar

def Metric.slice (g : Metric) (r : ℝ) : Data :=
  ⟨fun x => g.U (r,x),fun x => g.A (r,x),fun x => g.α (r,x),
   fun x => g.β (r,x),fun x => g.G (r,x),fun x => g.H (r,x),
   fun x => rad g.U (r,x),fun x => rad g.A (r,x)⟩

structure Equations (K : ℝ) (g : Metric) (p : Point) : Prop where
  positive : 0 < g.α p
  β : rad g.β p = √(g.α p)*p.1*
    h p.1 (g.U p) (g.α p) (rad g.U p) (ang g.U p) (rad g.A p) (ang g.A p) -
    exp (2*g.β p)*K^2/(4*p.1^3)
  constraint : ang g.β p = 2*p.1*(rad g.U p*ang g.U p +
    exp (4*g.U p)/(4*p.1^2)*rad g.A p*ang g.A p)
  α : rad g.α p = -g.α p*exp (2*g.β p)*K^2/p.1^3
  U : rad (rad g.U) p - g.α p*ang (ang g.U) p =
    -rad g.U p/p.1 + rad g.α p*rad g.U p/(2*g.α p) + ang g.α p*ang g.U p/2 +
    exp (4*g.U p)/(2*p.1^2)*((rad g.A p)^2 - g.α p*(ang g.A p)^2)
  A : rad (rad g.A) p - g.α p*ang (ang g.A) p =
    rad g.A p/p.1 + rad g.α p*rad g.A p/(2*g.α p) + ang g.α p*ang g.A p/2 -
    4*rad g.A p*rad g.U p + 4*g.α p*ang g.A p*ang g.U p
  G : rad g.G p = -g.A p*rad g.H p
  H : rad g.H p = exp (2*g.β p)*K/(√(g.α p)*p.1^3)

structure Development (L K : ℝ) (g : Metric) : Prop where
  U : Regular L g.U
  A : Regular L g.A
  α : Regular L g.α
  β : Regular L g.β
  G : Regular L g.G
  H : Regular L g.H
  equations : ∀ {p : Point}, 0 < p.1 → Equations K g p

/-- The unit twist existence theorem, proved in Tidal.AreaWave.Existence
for the original smooth periodic data and all R > 0. -/
def Existence :=
  ∀ r d, Admissible r d → ∃ g : Metric, Development 1 1 g ∧ g.slice r = d

end
end Tidal.Weaver
