import Tidal.Return.Initial

open Set Filter Topology Real
namespace Tidal.Frame
noncomputable section
open Turn
open scoped Classical

/-! An orthonormal frame for the vacuum two-torus metric.

Index O is the past unit normal; X,Y lie along the torus; B is
transverse. Multiply connection coefficients by ell = n N.
The four rates w,v,g,z are n/2 times w,u,y,z of the paper,
p = nD/2, H = nL-w, a = ell e_B(log N). -/

inductive Axis where
  | O | X | Y | B
  deriving DecidableEq

open Axis

structure Rates where
  n : ℝ
  w : ℝ
  v : ℝ
  g : ℝ
  z : ℝ
  p : ℝ
  H : ℝ
  a : ℝ

def tr (u : Rates) := u.H+u.w
def sign : Axis → ℝ
  | O => -1
  | _ => 1

/-- Scaled commutators, with the output index last. -/
def bracket (u : Rates) : Axis → Axis → Axis → ℝ
  | O,X,X => -u.w
  | X,O,X => u.w
  | O,Y,X => -2*u.v
  | Y,O,X => 2*u.v
  | O,Y,Y => u.n+u.w
  | Y,O,Y => -(u.n+u.w)
  | O,B,O => u.a
  | B,O,O => -u.a
  | O,B,Y => -2*u.p
  | B,O,Y => 2*u.p
  | O,B,B => tr u-u.n
  | B,O,B => u.n-tr u
  | X,B,X => u.g
  | B,X,X => -u.g
  | Y,B,X => 2*u.z
  | B,Y,X => -2*u.z
  | Y,B,Y => -u.g
  | B,Y,Y => u.g
  | _,_,_ => 0

/-- Gamma i j k is the k component of ell nabla_i e_j. -/
def gamma (u : Rates) : Axis → Axis → Axis → ℝ
  | O,O,B => u.a
  | O,X,Y => u.v
  | O,Y,X => -u.v
  | O,Y,B => u.p
  | O,B,O => u.a
  | O,B,Y => -u.p
  | X,O,X => u.w
  | X,O,Y => u.v
  | X,X,O => u.w
  | X,X,B => -u.g
  | X,Y,O => u.v
  | X,Y,B => -u.z
  | X,B,X => u.g
  | X,B,Y => u.z
  | Y,O,X => u.v
  | Y,O,Y => -(u.n+u.w)
  | Y,O,B => u.p
  | Y,X,O => u.v
  | Y,X,B => -u.z
  | Y,Y,O => -(u.n+u.w)
  | Y,Y,B => u.g
  | Y,B,O => u.p
  | Y,B,X => u.z
  | Y,B,Y => -u.g
  | B,O,Y => u.p
  | B,O,B => u.n-tr u
  | B,X,Y => u.z
  | B,Y,O => u.p
  | B,Y,X => -u.z
  | B,B,O => u.n-tr u
  | _,_,_ => 0

theorem torsion (u : Rates) (i j k : Axis) :
    gamma u i j k - gamma u j i k = bracket u i j k := by
  cases i <;> cases j <;> cases k <;> simp [gamma,bracket] <;> ring

theorem metric (u : Rates) (i j k : Axis) :
    sign k * gamma u i j k + sign j * gamma u i k j = 0 := by
  cases i <;> cases j <;> cases k <;> simp [gamma,sign]

theorem koszul (u : Rates) (i j k : Axis) :
    2*sign k*gamma u i j k =
    sign k*bracket u i j k - sign i*bracket u j k i + sign j*bracket u k i j := by
  rw [← torsion,← torsion,← torsion]
  linarith only [metric u i j k,metric u j k i,metric u k i j]

/-- t and b contain ell^2 times the respective frame derivatives
of the unscaled rates u/ell. The two orbit derivatives vanish. -/
structure Jet where
  u : Rates
  t : Rates
  b : Rates

def derivative (d : Jet) : Axis → Axis → Axis → Axis → ℝ
  | O => gamma d.t
  | B => gamma d.b
  | _ => fun _ _ _ => 0

def contract (f : Axis → ℝ) := f O + f X + f Y + f B

/-- The l component of ell^2 R(e_i,e_j)e_k. -/
def curvature (d : Jet) (i j k l : Axis) :=
  derivative d i j k l - derivative d j i k l + contract fun m =>
    gamma d.u j k m * gamma d.u i m l - gamma d.u i k m * gamma d.u j m l -
    bracket d.u i j m * gamma d.u m k l

def ricci (d : Jet) (i j : Axis) := contract fun m => curvature d m i j m
def Vacuum (d : Jet) := ∀ i j, ricci d i j = 0

end
end Tidal.Frame
