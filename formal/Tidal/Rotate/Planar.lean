import Tidal.Zoom.Inject

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

/-! A nonzero normalized twist turns the triangular frame.
Resolve the first transverse coordinate into the two time-independent
principal directions. The moving angle is just the direction of its
image under the diagonal flow. -/

structure Rotation where
  m : Profile
  c : ℝ
  s : ℝ
  unit : c^2+s^2 = 1

namespace Rotation
variable (g : Rotation) (u : ℝ)

def f (u : ℝ) := exp (-g.m.N*u)
def j (u : ℝ) := exp (-(1-g.m.N)*u)
def a (u : ℝ) := g.f u*g.c
def b (u : ℝ) := g.j u*g.s
def length (u : ℝ) := √(g.a u^2+g.b u^2)
def C (u : ℝ) := g.a u/g.length u
def S (u : ℝ) := g.b u/g.length u
def n (u : ℝ) := g.m.N*g.C u^2+(1-g.m.N)*g.S u^2
def D (u : ℝ) := 2*(2*g.m.N-1)*g.C u*g.S u
def ρ (u : ℝ) := 1/g.length u

theorem fpos : 0 < g.f u := exp_pos _
theorem jpos : 0 < g.j u := exp_pos _

theorem pos : 0 < g.length u := by
  apply sqrt_pos.mpr
  by_cases h : g.c = 0
  · have hs : g.s ≠ 0 := fun hh => by simpa [hh,h] using g.unit
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero (g.jpos u).ne' hs))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero (g.fpos u).ne' h)) (sq_nonneg _)

theorem square : g.length u^2 = g.a u^2+g.b u^2 := sq_sqrt (by positivity)

theorem circle : g.C u^2+g.S u^2 = 1 := by
  rw [C,S,div_pow,div_pow,← add_div,← g.square,div_self (pow_pos (g.pos u) _).ne']

theorem start : g.length 0 = 1 ∧ g.C 0 = g.c ∧ g.S 0 = g.s := by
  simp [C,S,length,a,b,f,j,g.unit]

theorem df : HasDerivAt g.f (-g.m.N*g.f u) u := by
  convert! ((hasDerivAt_id' u).const_mul (-g.m.N)).exp using 1
  unfold f; ring

theorem dj : HasDerivAt g.j (-(1-g.m.N)*g.j u) u := by
  convert! ((hasDerivAt_id' u).const_mul (-(1-g.m.N))).exp using 1
  unfold j; ring

theorem da : HasDerivAt g.a (-g.m.N*g.a u) u := by
  simpa only [a,mul_assoc] using! (g.df u).mul_const g.c

theorem db : HasDerivAt g.b (-(1-g.m.N)*g.b u) u := by
  simpa only [b,mul_assoc] using! (g.dj u).mul_const g.s

theorem dl : HasDerivAt g.length (-g.n u*g.length u) u := by
  have hp : 0 < g.a u^2+g.b u^2 := (g.square u) ▸ sq_pos_of_pos (g.pos u)
  convert! (((g.da u).pow 2).add ((g.db u).pow 2)).sqrt hp.ne' using 1
  simp only [n,C,S,Nat.cast_ofNat,Pi.add_apply,Pi.pow_apply,show √(g.a u^2+g.b u^2) = g.length u from rfl]
  have := g.pos u
  field_simp
  ring

theorem drho : HasDerivAt g.ρ (g.n u*g.ρ u) u := by
  convert! (hasDerivAt_const u (1:ℝ)).div (g.dl u) (g.pos u).ne' using 1
  unfold ρ
  have := g.pos u
  field_simp
  ring

theorem dc : HasDerivAt g.C (-(g.D u/2)*g.S u) u := by
  convert! (g.da u).div (g.dl u) (g.pos u).ne' using 1
  have hh : g.n u-g.m.N = -(2*g.m.N-1)*g.S u^2 := by
    rw [n]; linear_combination g.m.N*g.circle u
  rw [D,C]
  have := g.pos u
  field_simp
  linear_combination -g.a u*hh

theorem ds : HasDerivAt g.S (g.D u/2*g.C u) u := by
  convert! (g.db u).div (g.dl u) (g.pos u).ne' using 1
  have hh : g.n u-(1-g.m.N) = (2*g.m.N-1)*g.C u^2 := by
    rw [n]; linear_combination (1-g.m.N)*g.circle u
  rw [D,S]
  have := g.pos u
  field_simp
  linear_combination -g.b u*hh

end Rotation

end
end Tidal.Zoom
