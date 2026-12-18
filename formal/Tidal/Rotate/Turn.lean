import Tidal.Rotate.Model

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

/-! A constant spatial rotation of the last two axes leaves
only an exact differential in the first one-form. -/

namespace Rotation
variable (g : Rotation) (u r : ℝ) (v w : Axis → ℝ)

def fixed (u r : ℝ) (v : Axis → ℝ) : Axis → ℝ
  | .O => g.m.form u r v .O
  | .X => g.m.form u r v .X
  | .Y => g.m.a u*g.first u (v .Y) (v .B)
  | .B => g.m.a u*g.second u (v .Y) (v .B)

def metric (u r : ℝ) (v w : Axis → ℝ) := Frame.inner (g.fixed u r v) (g.fixed u r w)

theorem gram :
    Frame.inner (g.form u r v) (g.form u r w) = g.metric u r v w := by
  simp only [metric,Frame.inner,fixed,form,Y,B]
  linear_combination g.m.a u^2*(g.first u (v .Y) (v .B)*g.first u (w .Y) (w .B)+
    g.second u (v .Y) (v .B)*g.second u (w .Y) (w .B))*g.circle u

def potential (x y : ℝ) :=
  g.s*g.c*(y^2-x^2)/2 + g.s^2*x*y

def turn (p : Axis → ℝ) : Axis → ℝ
  | .O => p .O
  | .X => p .X+g.m.twist*g.potential (p .Y) (p .B)
  | .Y => g.c*p .Y-g.s*p .B
  | .B => g.s*p .Y+g.c*p .B

def back (p : Axis → ℝ) : Axis → ℝ
  | .O => p .O
  | .X => p .X-g.m.twist*g.potential (g.c*p .Y+g.s*p .B) (-g.s*p .Y+g.c*p .B)
  | .Y => g.c*p .Y+g.s*p .B
  | .B => -g.s*p .Y+g.c*p .B

theorem smooth : ContDiff ℝ ∞ g.turn ∧ ContDiff ℝ ∞ g.back := by
  constructor <;> apply contDiff_pi.mpr <;> intro i <;> cases i <;>
    simp only [turn,back,potential] <;> fun_prop

theorem inverse :
    Function.LeftInverse g.back g.turn ∧ Function.RightInverse g.back g.turn := by
  constructor <;> intro p <;> funext i <;> cases i <;> simp only [back,turn]
  · have hx : g.c*(g.c*p .Y-g.s*p .B)+g.s*(g.s*p .Y+g.c*p .B) = p .Y := by
      linear_combination p .Y*g.unit
    have hy : -g.s*(g.c*p .Y-g.s*p .B)+g.c*(g.s*p .Y+g.c*p .B) = p .B := by
      linear_combination p .B*g.unit
    rw [hx,hy,add_sub_cancel_right]
  all_goals first | linear_combination p .Y*g.unit | linear_combination p .B*g.unit | ring

def tangent (p v : Axis → ℝ) : Axis → ℝ
  | .X => v .X+g.m.twist*(p .B*v .Y - g.turn p .B*g.turn v .Y)
  | i => g.turn v i

theorem derivative (p : Axis → ℝ) (i : Axis) :
    HasDerivAt (fun t => g.turn (fun j => p j+t*v j) i) (g.tangent p v i) 0 := by
  have h (j : Axis) : HasDerivAt (fun t => p j+t*v j) (v j) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (p j))
  cases i with
  | O => exact h .O
  | Y => exact ((h .Y).const_mul g.c).sub ((h .B).const_mul g.s)
  | B => exact ((h .Y).const_mul g.s).add ((h .B).const_mul g.c)
  | X =>
    have hl := ((((h .B).pow 2).sub ((h .Y).pow 2)).const_mul (g.s*g.c)).div_const 2
    have hr := ((h .Y).const_mul (g.s^2)).mul (h .B)
    convert! ((h .X).add ((hl.add hr).const_mul g.m.twist)) using 1
    simp only [tangent,turn,Nat.cast_ofNat,zero_mul,add_zero]
    linear_combination -g.m.twist*p .B*v .Y*g.unit

theorem pull (p : Axis → ℝ) :
    g.metric (p .O) (p .B) v w =
      g.m.metric (g.turn p .O) (g.turn p .B) (g.tangent p v) (g.tangent p w) := by
  have hf (v) : g.m.form (g.turn p .O) (g.turn p .B) (g.tangent p v) =
      g.fixed (p .O) (p .B) v := by
    funext i
    cases i <;> simp only [Profile.form,tangent,turn,fixed,first,second,Profile.b,f,j] <;> ring
  rw [metric,Profile.metric,hf,hf]

end Rotation

end
end Tidal.Zoom
