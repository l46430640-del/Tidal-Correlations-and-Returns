import Tidal.Rotate.Rows

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

namespace Rotation

variable (g : Rotation) (u r : ℝ) (v : Axis → ℝ)

def form (u r : ℝ) (v : Axis → ℝ) : Axis → ℝ
  | .O => g.m.form u r v .O
  | .X => g.m.form u r v .X
  | .Y => g.m.a u*g.Y u (v .Y) (v .B)
  | .B => g.m.a u*g.B u (v .Y) (v .B)

theorem origin : g.form 0 0 v = v := by
  obtain ⟨h₁,h₂⟩ := g.initial (v .Y) (v .B)
  funext i
  cases i <;> simp [form,g.m.initial_form,h₁,h₂,Profile.a,g.m.initial.1]

theorem time (i : Axis) :
    HasDerivAt (fun t => g.form t r v i) (timeRow (g.state u).rates (g.form u r v) i) u := by
  cases i with
  | O => exact g.m.time u r v .O
  | X =>
    convert! g.m.time u r v .X using 1
    simp [timeRow,state,Profile.state,Polar.rates,form]
  | Y =>
    convert! ((g.m.da u).mul (g.dY u (v .Y) (v .B))) using 1
    simp only [timeRow,state,Profile.state,Polar.rates,form,Profile.y]
    ring
  | B =>
    convert! ((g.m.da u).mul (g.dB u (v .Y) (v .B))) using 1
    simp only [timeRow,state,Profile.state,Polar.rates,form,Profile.y,tr]
    ring

theorem space (i : Axis) :
    HasDerivAt (fun x => g.form u x v i)
      (g.ρ u*spaceRow (g.state u).rates (-g.drift u*(g.state u).ζ) (g.form u r v) i) r := by
  cases i
  all_goals simp [spaceRow,form,state,Profile.state,Polar.rates]
  all_goals first | exact hasDerivAt_const .. | skip
  convert! (((((hasDerivAt_id' r).const_mul g.m.twist).mul_const (v .Y)).const_add
    (v .X)).div_const (g.m.a u)) using 1
  rw [Profile.twist,Profile.z₁,← g.m.asq]
  have := g.m.apos u
  field_simp
  linear_combination g.m.z*g.reduced u (v .Y) (v .B)

def model (u r : ℝ) : Space :=
  pack (g.state u) (g.ρ u) (g.drift u) (fun i => g.form u r (Zoom.unit i))

theorem homogeneous : Solves law univ g.model := by
  refine ⟨isOpen_univ,?_,?_⟩
  · intro t _ r
    exact temporal (p := g.state) (ρ := g.ρ) (b := g.drift)
      (C := fun s i => g.form s r (Zoom.unit i)) (g.flow t) (g.drho t) (g.dbeta t)
      (fun _ _ => g.time ..)
  intro t _ r
  apply spatial (p := fun _ => g.state t) (d := g.ρ t) (f := g.drift t)
    (C := fun y i => g.form t y (Zoom.unit i))
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [coords,Polar.turn,state,Profile.state,Polar.bend] <;>
      exact hasDerivAt_const ..
  exact fun _ _ => g.space ..

theorem start_model : g.model 0 0 = center (g.state 0) := by
  simp [model,center,ρ,drift,g.start.1,(g.initial 0 1).1,g.origin]

end Rotation

end
end Tidal.Zoom
