import Tidal.Pencil.Levels
import Tidal.Frame.Coframe
import Tidal.Return.Away
import Mathlib.LinearAlgebra.Matrix.Trace

open Set Filter Topology Real
namespace Tidal.Tides
noncomputable section
open Turn Tidal.Frame Residue Pencil
open scoped Classical

/-! Remove one common complex phase. The resulting pencil is
linear in t = h + i*zeta; its coefficient of t is a rank-one
perturbation of a scalar matrix. -/

variable {F : Type} [CommRing F]

attribute [ext] Tidal.Frame.Sym

structure Input (F : Type) where
  n : F
  H : F
  D : F
  P : F
  J : F
  C : F
  t : F

def pencil (r : Input F) : Sym F :=
  let e := r.J^2+r.P^2
  ⟨2*r.H*r.P-2*r.C*r.J+(e-3*r.P^2)*r.t,
   2*r.C*r.P+2*(r.H-r.n)*r.J-3*r.J*r.P*r.t,
   r.D*r.J,
   2*r.C*r.J-2*(r.H-r.n)*r.P+(e-3*r.J^2)*r.t,
   -r.D*r.P,
   e*r.t-2*r.P*r.n⟩

def minor (m : Sym F) := m.yy*m.bb-m.yb^2
def I (m : Sym F) := m.xx^2-minor m+m.xy^2+m.xb^2
def J (m : Sym F) :=
  m.xx*minor m+2*m.xy*m.xb*m.yb-m.xy^2*m.bb-m.xb^2*m.yy

def quad (r : Input F) := I (pencil r)
def cubic (r : Input F) := J (pencil r)

theorem trace (r : Input F) : (pencil r).xx+(pencil r).yy+(pencil r).bb = 0 := by
  simp only [pencil]
  ring

theorem characteristic (m : Sym F) (ht : m.xx+m.yy+m.bb = 0) (x : F) :
    Matrix.det (x • (1 : Matrix (Fin 3) (Fin 3) F)-Matrix.of m.entry) =
      x^3-I m*x-J m := by
  simp [Matrix.det_fin_three,Sym.entry,I,J,minor]
  linear_combination (m.xx*x-x^2)*ht

theorem invariants (m : Sym F) (ht : m.xx+m.yy+m.bb = 0) :
    let w := Matrix.of m.entry
    Matrix.trace (w^2) = 2*I m ∧ Matrix.trace (w^3) = 3*J m := by
  constructor
  · simp [Matrix.trace,Fin.sum_univ_succ,pow_two,Sym.entry,I,minor]
    linear_combination (m.yy+m.bb-m.xx)*ht
  simp [Matrix.trace,Fin.sum_univ_succ,pow_succ,Sym.entry,J,minor]
  linear_combination
    (m.xx^2+m.yy^2+m.bb^2-m.xx*m.yy-m.xx*m.bb-m.yy*m.bb+3*(m.xy^2+m.xb^2+m.yb^2))*ht

def phase (r : Polar) : ℂ := ⟨r.h,r.ζ⟩

def data (r : Polar) : Input ℂ :=
  ⟨r.n,r.H,r.D,r.P,r.J,r.C,phase r⟩

def times (a : F) (m : Sym F) : Sym F :=
  ⟨a*m.xx,a*m.xy,a*m.xb,a*m.yy,a*m.yb,a*m.bb⟩

theorem pencil_eq {r : Polar} (h : r.valid) :
    W r.rates r.jet.b = times (phase r/4) (pencil (data r)) := by
  have ha := h.2.2
  have he := h.2.1
  ext1 <;> apply Complex.ext <;>
    simp [W,E,Frame.M,combine,Polar.rates,Polar.jet,Polar.turn,Polar.diff,Polar.bend,
      times,data,phase,pencil,pow_two] <;> ring_nf
  all_goals linear_combination he/4-(r.J^2+r.P^2)*ha/4

end
end Tidal.Tides
