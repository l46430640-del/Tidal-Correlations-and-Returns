import Tidal.Singular.Source
import Tidal.Strip.Conserved

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LocalWave
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {u : α × ℝ → X → State}

def invn (y : State) := Complex.exp (-y .l)
def twist (y : State) := Complex.exp (2*y .d)
def area (T : ℂ) := Complex.exp (-2*T)
def length (y : State) := Complex.exp (2*y .f)
def other (T : ℂ) (y : State) := Complex.exp (-2*(T+y .f))

def energy (T : ℂ) (y : State) :=
  y .w ^ 2 + invn y ^ 2 * (area T * y .s ^ 2 + other T y * y .m ^ 2 + length y * y .p ^ 2)

/-- In physical variables, slots m,s,p stand for M, f_x and F.
The last two polarization equations are expanded in the spatial jet. -/
def rhs (T : ℂ) (y v : State) : State
  | .w => area T * invn y ^ 2 * (v .s - v .l * y .s) +
      invn y ^ 2 * (other T y * y .m ^ 2 - length y * y .p ^ 2) +
      twist y * y .w / 2
  | .f => y .w
  | .d => 1 + (twist y - energy T y) / 4
  | .l => -twist y / 2
  | .m => length y * invn y * (v .p + (2 * y .s - v .l) * y .p)
  | .s => v .w
  | .p => other T y * invn y * (v .m - (2 * y .s + v .l) * y .m)

def residual (y v : State) := Complex.exp (y .l) *
  (2 * v .d + y .w * y .s) + y .p * y .m

def velocity (e : X) (u : α × ℝ → X → State) (z : α × ℝ) (x : X) :=
  rhs z.2 (u z x) (jet e u z x)

def constraint (e : X) (u : α × ℝ → X → State) (z : α × ℝ) (x : X) :=
  residual (u z x) (jet e u z x)

structure Flow (B : Band α) (R : Submodule ℝ X) (e : X) (u : α × ℝ → X → State) : Prop where
  reg : ∀ i, Regular B R (fun z x => u z x i)
  time : ∀ i, Time B (fun z x => u z x i) (fun z x => velocity e u z x i)
  slope : ∀ᶠ z in (B.space X).l, jet e u z.1 z.2 .f = u z.1 z.2 .s

def Exact (B : Band α) (R : Submodule ℝ X) (e : X) (u : α × ℝ → X → State) : Prop :=
  Flow B R e u ∧ ∀ᶠ z in (B.space X).l, constraint e u z.1 z.2 = 0

theorem Flow.space (h : Flow B R e u) (i : Slot) :
    Space B e (fun z x => u z x i) (fun z x => jet e u z x i) := (h.reg i).space e

theorem Flow.heightX (h : Flow B R e u) :
    Space B e (fun z x => u z x .f) (fun z x => u z x .s) :=
  (h.space .f).eq h.slope

end
end Tidal.LocalWave
