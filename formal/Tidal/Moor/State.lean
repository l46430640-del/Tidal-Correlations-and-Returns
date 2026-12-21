import Tidal.Evolve.Return
import Tidal.Collar.Germ
import Tidal.AreaWave.Control

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Moor
noncomputable section
open scoped NNReal

open Real Weighted Collar Amplify AreaWave Evolve
open scoped ContDiff ENat
variable {a b x y z t s P A κ θ B C w h δ ν c r ε q : ℝ} {o : Turn.Orbit}
  {k m : ℕ} {p d : Piece} {f g : Row} {v u : Sheet} {K J : Set ℝ}

def data (A : ℝ) (p : Piece) (x : ℝ) : AreaWave.State :=
  pack (-A-log (p.p .n x)) (2*p.d x-log 2)
    (p.U A 0 x) (p.U A 2 x) (p.U A 1 x) (p.U A 3 x)

def energy (f : Row) (x : ℝ) := W f x^2 + Y f x^2 + M f x^2 + N f x^2
def current (f : Row) (x : ℝ) := W f x*Y f x + M f x*N f x
def balance (f : Row) := ∀ x, exp (f x 0)*deriv (col f 1) x + current f x = 0

structure Ready (P : ℝ) (f : Row) : Prop where
  period : 0 < P
  smooth : ContDiff ℝ ∞ f
  repeats : Function.Periodic f P
  balanced : balance f
  active : ∃ x, 0 < energy f x

structure Run (P A : ℝ) (f : Row) (u : Sheet) : Prop where
  driven : Driven u (fun _ => 1) P
  start : row u A = f
  balanced : ∀ t, balance (row u t)

theorem unpack {v : ℝ → AreaWave.State} {l b w y u z : ℝ}
    (h : v x = pack l b w y u z) :
    W v x = w ∧ Y v x = y ∧ M v x = u ∧ N v x = z := by
  simp only [W,Y,M,N,h,pack,Matrix.cons_val]
  constructor
  · ring
  exact ⟨by ring,by ring,by ring⟩

theorem entries (p : Piece) (A x : ℝ) :
    W (data A p) x = p.U A 0 x ∧ Y (data A p) x = p.U A 2 x ∧
    M (data A p) x = p.U A 1 x ∧ N (data A p) x = p.U A 3 x := unpack rfl

theorem at_point (hp : p.Germ d x) (A : ℝ) : data A p x = data A d x := by
  have hu (i : Fin 4) : p.U A i x = d.U A i x :=
    (hp.signals A (.inr (some i))).self_of_nhds
  rw [data,data,(hp.field .n).self_of_nhds,hp.twist.self_of_nhds,hu,hu,hu,hu]

theorem move (A : ℝ) (p : Piece) (z x : ℝ) : data A (p.move z) x = data A p (x+z) := by
  have hu (i : Fin 4) : (p.move z).U A i x = p.U A i (x+z) :=
    congrFun (p.move_signal z A (.inr (some i))) x
  rw [data,data,hu,hu,hu,hu]; rfl

theorem repeats (hp : p.move P = p) (A : ℝ) : Function.Periodic (data A p) P := by
  intro x
  rw [← move,hp]

end
end Tidal.Moor
