import Tidal.Soliton.Asymptotes

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Soliton
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {s : Scale α} {R : Submodule ℝ X} {e : X} {i : Bool} {a b : α → ℝ}
variable {p : Parameters α X}
open LocalWave (Match fields)
variable {c : Bool} {δ : ℝ}
variable {y u : α × ℝ → X → State}

theorem physical_match (h : Match s R a (fields y a) (fields u a)) (i : Bool) :
    Match s R a (fields (Leg.view i y) a) (fields (Leg.view i u) a) := by
  have hn (j : Slot) : Accurate s R a (fun m x => -fields y a m x j)
      (fun m x => -fields u a m x j) :=
    (h j).symm.point fun _ _ => by ring
  have hs (j : Slot) (d : α → ℂ) : Accurate s R a (fun m x => fields y a m x j - d m)
      (fun m x => fields u a m x j - d m) :=
    (h j).point fun _ _ => by ring
  intro j
  cases i <;> cases j <;> simp only [fields,Leg.view,Leg.change,
    Bool.false_eq_true,if_true,if_false]
  all_goals first
    | exact h _
    | exact hn _
    | exact hs .f (fun m => a m)
    | exact hs .w (fun _ => 1)

namespace Parameters
variable (p : Parameters α X) (i : Bool) (j : α → X → ℂ)

/-- In active coordinates the height intercept changes by twice
the signed logarithmic offset on either type of reflection. -/
def step : Parameters α X where
  r a x := p.r a x - 1
  n := p.n
  j := j
  o := p.j
  H a x := p.H a x - 2 * p.ell a x
  d a x := p.d a x - Leg.flag i * (p.H a x - p.ell a x)

omit [NormedSpace ℂ X] in
theorem next_height (z : α × ℝ) (x : X) :
    (p.step i j).incoming z x = z.2 - p.outgoing z x := by
  simp only [incoming,outgoing,phase,step]
  ring

omit [NormedSpace ℂ X] in
theorem next_twist (z : α × ℝ) (x : X) :
    (p.step i j).line (!i) z x = p.after i z x := by
  cases i <;> simp [step,line,after,phase,incoming,drift,Leg.flag]
  ring

theorem next_slope (e : X) (z : α × ℝ) (x : X) :
    Jets.D e ((p.step i j).incoming z) x = -Jets.D e (p.outgoing z) x := by
  rw [show (p.step i j).incoming z = fun x => (z.2:ℂ) - p.outgoing z x
    from funext (p.next_height i j z)]
  simp [Jets.D,fderiv_const_sub]

theorem incoming_other (e : X) (z : α × ℝ) (x : X) :
    p.edge i false e z x .p = p.o z.1 x := by
  change p.o z.1 x + Jets.D e (fun _ => 0) x = _
  simp [Jets.D]

set_option maxHeartbeats 400000 in
theorem exchange {z : α × ℝ} {x : X}
    (hj : j z.1 x = p.o z.1 x + Jets.D e (p.jump true z.1) x) :
    Leg.view i (p.edge i true e) z x =
    Leg.view (!i) ((p.step i j).edge (!i) false e) z x := by
  have hm := p.next_twist i j z x
  have hf := p.next_height i j z x
  have hs := p.next_slope i j e z x
  have hp := (p.step i j).incoming_other (!i) e z x
  funext k
  cases i <;> cases k <;> simp only [Leg.view,Leg.change,Bool.false_eq_true,
    Bool.not_false,Bool.not_true,if_false,if_true]
  all_goals simp only [Bool.not_false,Bool.not_true] at hm hp
  all_goals
    first
    | exact hm.symm
    | exact hp.symm
    | simp only [edge,baseB,face,if_true,Bool.false_eq_true,if_false,
        hf,hs] <;> simp [l,step,hj]

end Parameters

end
end Tidal.Soliton
