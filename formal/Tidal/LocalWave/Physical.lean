import Tidal.LocalWave.Join
import Tidal.Jets.Slice

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LocalWave
noncomputable section
open scoped NNReal

open Bounds Strip Singular Jets
abbrev Values := Slot → ℝ

def complexify (u : Values) : State := fun i => u i

def restrict (u : State) : Values := fun i => (u i).re

theorem of_real {y : State} (hy : ∀ j, (y j).im = 0) : complexify (restrict y) = y := by
  funext j
  exact Complex.ext rfl (hy j).symm

def density (y : Values) := Real.exp (y .l)
def inverse (y : Values) := Real.exp (-y .l)
def Y (y : Values) := Real.exp (y .f)
def D (y : Values) := Real.exp (y .d)
def Z (t : ℝ) (y : Values) := Real.exp (-(t+y .f))
def speed (t : ℝ) (y : Values) := Real.exp (-t) * inverse y
def amplitude (t : ℝ) (y : Values) := Z t y * inverse y * y .m
def gradient (t : ℝ) (y : Values) := speed t y * y .s
def shear (y : Values) := Y y * inverse y * y .p

def normSq (t : ℝ) (y : Values) :=
  y .w ^ 2 + amplitude t y ^ 2 + gradient t y ^ 2 + shear y ^ 2

def current (t : ℝ) (y : Values) := Z t y ^ 2 * inverse y * y .m
def momentum (y v : Values) := density y * (2 * v .d + y .w * y .s) + y .p * y .m

def evolution (t : ℝ) (y v : Values) : Values
  | .w => speed t y ^ 2 * (v .s - v .l * y .s) + amplitude t y ^ 2 -
      shear y ^ 2 + D y ^ 2 * y .w / 2
  | .f => y .w
  | .d => 1 + (D y ^ 2 - normSq t y) / 4
  | .l => -D y ^ 2 / 2
  | .m => Y y ^ 2 * inverse y * (v .p + (2 * y .s - v .l) * y .p)
  | .s => v .w
  | .p => Z t y ^ 2 * inverse y * (v .m - (2 * y .s + v .l) * y .m)

theorem momentum_cast (y v : Values) : (momentum y v:ℂ) =
    residual (complexify y) (complexify v) := by
  simp [momentum,density,residual,complexify,Complex.ofReal_exp]

theorem current_cast (t : ℝ) (y : Values) : (current t y:ℂ) =
    other t (complexify y) * invn (complexify y) * complexify y .m := by
  simp [current,Z,inverse,other,invn,complexify,Complex.ofReal_exp,← Complex.exp_nat_mul]
  ring_nf
  simp

theorem evolution_cast (t : ℝ) (y v : Values) :
    complexify (evolution t y v) = rhs t (complexify y) (complexify v) := by
  funext j
  cases j <;> simp [evolution,rhs,energy,normSq,amplitude,gradient,shear,speed,inverse,D,Y,Z,
    area,other,invn,twist,length,complexify,Complex.ofReal_exp,mul_pow,← Complex.exp_nat_mul] <;>
    ring_nf
  simp

structure Wave where
  y : ℝ → ℝ → Values
  q : ℝ → ℝ → ℝ

namespace Wave

def grad (w : Wave) (t x : ℝ) : Values := fun i => deriv (fun r => w.y t r i) x

/-- The real equations in logarithmic area time, with the auxiliary
spatial derivative and the momentum constraint imposed pointwise. -/
structure At (w : Wave) (a t x : ℝ) : Prop where
  time : ∀ i, HasDerivWithinAt (fun r => w.y r x i)
    (evolution t (w.y t x) (w.grad t x) i) (Ici a) t
  space : ∀ i, DifferentiableAt ℝ (fun r => w.y t r i) x
  slope : w.grad t x .f = w.y t x .s
  constraint : momentum (w.y t x) (w.grad t x) = 0
  time_q : HasDerivWithinAt (fun r => w.q r x) (current t (w.y t x)) (Ici a) t
  space_q : HasDerivAt (w.q t) (w.y t x .p) x

end Wave

end
end Tidal.LocalWave
