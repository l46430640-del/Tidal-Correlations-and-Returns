import Tidal.LocalWave.Constraint

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Leg
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X} {i : Bool}
  {y u : α × ℝ → X → State}

/-- In these coordinates the slots w,f,m,s,p mean V,B,J,B_x,O.
The two possible walls are curvature (false) and polarization (true). -/
def flag (i : Bool) : ℂ := if i then 1 else 0

def main (y : State) := Complex.exp (-2*y .f)
def inactive (T : ℂ) (y : State) := Complex.exp (-2*(T - y .f))
def I (y : State) := Complex.exp (-y .l)
def K (y : State) := main y * I y ^ 2 * y .m ^ 2
def energy (y : State) := y .w^2 + K y
def gradient (y v : State) := v .m - (2*v .f + v .l)*y .m

def ideal (i : Bool) (y v : State) : State
  | .f => y .w
  | .w => K y
  | .l | .m => 0
  | .s => v .w
  | .p => main y * I y * gradient y v
  | .d => 1 - ((y .w - flag i)^2 + K y)/4

def transverse (T : ℂ) (y : State) := LocalWave.area T * I y ^ 2 * y .s ^ 2 +
  inactive T y * I y ^ 2 * y .p ^ 2

def force (i : Bool) (T : ℂ) (y v : State) :=
  LocalWave.area T * I y ^ 2 * (v .s - v .l * y .s) -
    inactive T y * I y ^ 2 * y .p ^ 2 + LocalWave.twist y * (y .w - flag i) / 2

def rhs (i : Bool) (T : ℂ) (y v : State) : State
  | .f => y .w
  | .w => K y + force i T y v
  | .l => -LocalWave.twist y / 2
  | .m => inactive T y * I y * (v .p + (2*v .f - v .l)*y .p)
  | .s => v .w
  | .p => main y * I y * gradient y v
  | .d => ideal i y v .d + (LocalWave.twist y - transverse T y)/4

structure Flow (B : Band α) (R : Submodule ℝ X) (e : X) (i : Bool)
    (y : α × ℝ → X → State) : Prop where
  reg : ∀ j, Regular B R (fun z x => y z x j)
  time : ∀ j, Time B (fun z x => y z x j)
    (fun z x => rhs i z.2 (y z x) (jet e y z x) j)
  slope : ∀ᶠ z in (B.space X).l, jet e y z.1 z.2 .f = y z.1 z.2 .s

def change (i : Bool) (T : ℂ) (y : State) : State
  | .w => if i then y .w - 1 else -y .w
  | .f => if i then y .f - T else -y .f
  | .l => y .l
  | .d => y .d
  | .m => if i then y .m else y .p
  | .s => if i then y .s else -y .s
  | .p => if i then y .p else y .m

def view (i : Bool) (y : α × ℝ → X → State) (z : α × ℝ) (x : X) :=
  change i z.2 (y z x)

def changeX (i : Bool) (v : State) : State
  | .w => if i then v .w else -v .w
  | j => change i 0 v j

def changeT (i : Bool) (v : State) : State
  | .f => if i then v .f - 1 else -v .f
  | j => changeX i v j

end
end Tidal.Leg
