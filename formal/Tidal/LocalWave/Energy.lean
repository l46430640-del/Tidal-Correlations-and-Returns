import Tidal.LocalWave.Equation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LocalWave
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {u : α × ℝ → X → State}

def energyX (T : ℂ) (y v : State) :=
  2 * y .w * v .w +
    2 * invn y * (invn y * (-v .l)) *
      (area T * y .s ^ 2 + other T y * y .m ^ 2 + length y * y .p ^ 2) +
    invn y ^ 2 * (area T * (2 * y .s * v .s) +
      (other T y * (-2*y .s) * y .m ^ 2 + other T y * (2 * y .m * v .m)) +
      (length y * (2*y .s) * y .p ^ 2 + length y * (2 * y .p * v .p)))

def dVelocityX (T : ℂ) (y v : State) :=
  (twist y * (2*v .d) - energyX T y v)/4

theorem cancel (T : ℂ) (y v : State) :
    Complex.exp (y .l) * rhs T y v .l * (2*v .d + y .w*y .s) +
      Complex.exp (y .l) * (2*dVelocityX T y v + (rhs T y v .w*y .s + y .w*rhs T y v .s)) +
      (rhs T y v .p * y .m + y .p * rhs T y v .m) = 0 := by
  have h : rhs T y v .l * (2*v .d + y .w*y .s) +
      (2*dVelocityX T y v + (rhs T y v .w*y .s + y .w*rhs T y v .s)) =
      -invn y * (rhs T y v .p * y .m + y .p * rhs T y v .m) := by
    simp only [rhs,dVelocityX,energyX]
    ring
  rw [mul_assoc, ← mul_add, h, ← mul_assoc, mul_neg,invn, ← Complex.exp_add,
    add_neg_cancel,Complex.exp_zero]
  ring

namespace Flow
variable (h : Flow B R e u)
include h

theorem energy_regular : Regular B R (fun z x => energy z.2 (u z x)) := by
  have hT : Regular B R (fun z _ => (z.2:ℂ)) := .time
  have h₂ : Regular B R (fun _ _ => 2) := .const (by simp)
  have hI := ((h.reg .l).neg.exp).pow 2
  have hA := ((h₂.neg.mul hT).exp).mul ((h.reg .s).pow 2)
  have hZ := ((h₂.neg.mul (hT.add (h.reg .f))).exp).mul ((h.reg .m).pow 2)
  have hY := ((h₂.mul (h.reg .f)).exp).mul ((h.reg .p).pow 2)
  exact ((h.reg .w).pow 2).add (hI.mul ((hA.add hZ).add hY))

theorem d_regular : Regular B R (fun z x => velocity e u z x .d) := by
  have hD := ((Regular.const (c := 2) (by simp)).mul (h.reg .d)).exp
  have h₁ : Regular B R (fun _ _ => 1) := .const rfl
  have h₄ : Regular B R (fun _ _ => 4) := .const (by simp)
  exact h₁.add ((hD.sub h.energy_regular).div h₄ (.of_forall fun _ => by norm_num))

theorem energy_space :
    Space B e (fun z x => energy z.2 (u z x))
      (fun z x => energyX z.2 (u z x) (jet e u z x)) := by
  have hT := Space.constant (B := B) (e := e) (fun z => (z.2:ℂ))
  have hI := (h.space .l).neg.exp.pow 2
  have hA := (hT.left (-2)).exp.mul ((h.space .s).pow 2)
  have hZ := ((hT.add h.heightX).left (-2)).exp.mul ((h.space .m).pow 2)
  have hY := (h.heightX.left 2).exp.mul ((h.space .p).pow 2)
  apply (((h.space .w).pow 2).add (hI.mul ((hA.add hZ).add hY))).point
  intro z x
  simp [energyX,invn,area,other,length]
  ring

theorem d_space : Space B e (fun z x => velocity e u z x .d)
    (fun z x => dVelocityX z.2 (u z x) (jet e u z x)) := by
  have hD := ((h.space .d).left 2).exp
  apply ((Rate.const 1).add ((hD.sub h.energy_space).div 4)).point
  intro z x
  exact zero_add _

end Flow

end
end Tidal.LocalWave
