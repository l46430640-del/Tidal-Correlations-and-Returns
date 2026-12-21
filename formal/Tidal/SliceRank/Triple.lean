import Tidal.Circuit.Angle
import Tidal.Rigidity.Witness

open Set Filter Topology Metric MeasureTheory
namespace Tidal.SliceRank
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped Classical ComplexConjugate
variable {H n p W J E t θ s x y : ℝ} {z : ℂ} {o : Orbit}

/-- The two partial derivatives of the quadratic curvature invariant
have a common complex factor. What remains is a pair of real cubics. -/
structure Cubic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Cubic.eval (u : Cubic) (z : ℂ) := (u.a : ℂ) + u.b*z + u.c*z^2 + u.d*z^3
def Cubic.pole (u : Cubic) := u.a-u.b+u.c-u.d

theorem Cubic.north (u : Cubic) : u.eval (-1) = u.pole := by
  simp only [eval,pole]
  push_cast
  ring

def radial (H p A B C a b c : ℝ) : Cubic :=
  ⟨4*H*A+p*B/2+a,4*H*B-2*p*A+p*C+b,4*H*C-5*p*B/2+c,-3*p*C⟩

def angular (W J A B C : ℝ) : Cubic :=
  ⟨2*W*A-J*B/2,3*W*B-2*J*A-J*C,4*W*C-5*J*B/2,-3*J*C⟩

def dA (H n p W J E : ℝ) := 6*(-(H*E-n*J^2)*J^2+E*J*p*W-2*E*n*W^2)
def dB (H n p W J E : ℝ) := 6*W*((H*E-n*J^2)*J+4*E*J*n-E*p*W)
def dC (n J E : ℝ) := -12*E*J^2*n

def L (H n p W J E : ℝ) := radial H p
  (evenPart H n p W J E) (oddPart H n p W J E) (3*E^2)
  (dA H n p W J E) (dB H n p W J E) (dC n J E)

def M (H n p W J E : ℝ) := angular W J
  (evenPart H n p W J E) (oddPart H n p W J E) (3*E^2)

theorem opposite (H n p W J E : ℝ) (z : ℂ) :
    (L H n (-p) W (-J) E).eval z = (L H n p W J E).eval (-z) ∧
    (M H n (-p) W (-J) E).eval z = (M H n p W J E).eval (-z) := by
  simp only [Cubic.eval,L,M,radial,angular,dA,dB,dC,evenPart,oddPart]
  push_cast
  constructor <;> ring

end
end Tidal.SliceRank
