import Tidal.Leg.Right

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Leg
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X} {i : Bool}
  {y u : α × ℝ → X → State}
variable {v h : α × ℝ → X → State} {k : α × ℝ → X → ℂ} {σ : α → ℂ}
variable {η : α → X → State} {b : α → ℝ}
open LocalWave (fields dx Match Valid)
variable {t : α → X → State} {s : Scale α} {a : α → ℝ}

def orient (i : Bool) (T : ℂ) (u : State) : State
  | .f => if i then u .f + T else -u .f
  | .w => if i then u .w + 1 else -u .w
  | j => change i 0 u j

def input (i : Bool) (b : α → ℝ) (t : α → X → State) (a : α) (x : X) :=
  orient i (b a) (t a x)

theorem invert (i : Bool) (T : ℂ) (u : State) : change i T (orient i T u) = u := by
  funext j
  cases i <;> cases j <;> simp [change,orient]

theorem input_slope (i : Bool) (b : α → ℝ) (h : Valid s e t) :
    ∀ᶠ z in (s.space X).l, dx e (input i b t) z.1 z.2 .f = input i b t z.1 z.2 .s := by
  filter_upwards [h] with z hz
  have he := hz.1
  unfold dx Jets.D at he
  cases i <;> simp [dx,Jets.D,input,orient,change,fderiv_fun_neg,fderiv_add_const,he]

theorem input_match (h : Match s R b t (fields (view i y) b)) :
    Match s R b (input i b t) (fields y b) := by
  intro j
  cases i <;> cases j
  · apply (h .w).symm.point
    intro z x
    simp only [input,orient,fields,view,change,Bool.false_eq_true,if_false]
    ring
  · apply (h .f).symm.point
    intro z x
    simp only [input,orient,fields,view,change,Bool.false_eq_true,if_false]
    ring
  · exact h .d
  · exact h .l
  · exact h .p
  · apply (h .s).symm.point
    intro z x
    simp only [input,orient,fields,view,change,Bool.false_eq_true,if_false]
    ring
  · exact h .m
  · apply (h .w).point
    intro z x
    simp only [input,orient,fields,view,change,if_true]
    ring
  · apply (h .f).point
    intro z x
    simp only [input,orient,fields,view,change,if_true]
    ring
  · exact h .d
  · exact h .l
  · exact h .m
  · exact h .s
  · exact h .p

theorem physical_error (h : ∀ j, Fast B R (fun z x => u z x j - y z x j)) (j : Slot) :
    Fast B R (fun z x => view i u z x j - view i y z x j) := by
  cases i <;> cases j
  · apply (h .w).neg.point
    intro z x
    simp only [view,change,Bool.false_eq_true,if_false]
    ring
  · apply (h .f).neg.point
    intro z x
    simp only [view,change,Bool.false_eq_true,if_false]
    ring
  · exact h .d
  · exact h .l
  · exact h .p
  · apply (h .s).neg.point
    intro z x
    simp only [view,change,Bool.false_eq_true,if_false]
    ring
  · exact h .m
  · apply (h .w).point
    intro z x
    simp only [view,change,if_true]
    ring
  · apply (h .f).point
    intro z x
    simp only [view,change,if_true]
    ring
  · exact h .d
  · exact h .l
  · exact h .m
  · exact h .s
  · exact h .p

omit [NormedSpace ℂ X] in
theorem physical_last (h : ∀ᶠ z in (s.space X).l,
    fields u b z.1 z.2 = input i b t z.1 z.2) :
    ∀ᶠ z in (s.space X).l, fields (view i u) b z.1 z.2 = t z.1 z.2 := by
  filter_upwards [h] with z hz
  change change i (b z.1) (fields u b z.1 z.2) = t z.1 z.2
  rw [hz]
  exact invert i _ _

end
end Tidal.Leg
