import Tidal.Leg.Equation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Leg
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X} {i : Bool}
  {y u : α × ℝ → X → State}

theorem change_radiation (T : ℂ) (y : State) :
    LocalWave.other T (change false T y) = inactive T y ∧
    LocalWave.length (change false T y) = main y ∧
    LocalWave.other T (change true T y) = main y ∧
    LocalWave.length (change true T y) = inactive T y := by
  simp only [LocalWave.other,LocalWave.length,change,if_false,if_true,Bool.false_eq_true,
    inactive,main]
  refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> ring

theorem change_rhs (i : Bool) (T : ℂ) (y v : State) (hs : v .f = y .s) :
    changeT i (rhs i T y v) =
      LocalWave.rhs T (change i T y) (changeX i v) := by
  obtain ⟨ha,hb,hc,hd⟩ := change_radiation T y
  funext j
  cases i <;> cases j <;>
    simp only [LocalWave.rhs,LocalWave.energy,ha,hb,hc,hd,LocalWave.invn,
      LocalWave.twist,changeT,changeX,change,rhs,force,transverse,gradient,K,I,ideal,
      flag,hs,Bool.false_eq_true,if_true,if_false] <;> ring

namespace Flow
variable (q : Flow B R e i y)
include q

theorem transformed_regular (j : Slot) :
    Regular B R (fun z x => view i y z x j) := by
  cases i <;> cases j <;> simp only [view,change,Bool.false_eq_true,if_false,if_true]
  all_goals first
    | exact q.reg _
    | exact (q.reg _).neg
    | exact (q.reg .w).sub (Regular.const (c := 1) rfl)
    | exact (q.reg .f).sub Regular.time

theorem transformed_space (j : Slot) :
    Space B e (fun z x => view i y z x j)
      (fun z x => changeX i (jet e y z x) j) := by
  have h (j : Slot) : Space B e (fun z x => y z x j) (fun z x => jet e y z x j) :=
    (q.reg j).space e
  cases i <;> cases j <;>
    simp only [view,changeX,change,Bool.false_eq_true,if_false,if_true,sub_zero]
  all_goals first
    | exact h _
    | exact (h _).neg
    | exact ((h .w).sub (Rate.const 1)).point fun _ _ => sub_zero _
    | exact ((h .f).sub (Space.constant fun z => (z.2:ℂ))).point fun _ _ => sub_zero _

theorem transformed_time (j : Slot) :
    Time B (fun z x => view i y z x j)
      (fun z x => changeT i (rhs i z.2 (y z x) (jet e y z x)) j) := by
  cases i <;> cases j <;>
    simp only [view,changeT,changeX,change,Bool.false_eq_true,if_false,if_true]
  all_goals first
    | exact q.time _
    | exact (q.time _).neg
    | exact ((q.time .w).sub (Rate.const 1)).point fun _ _ => sub_zero _
    | exact (q.time .f).sub Time.clock

theorem physical : LocalWave.Flow B R e (view i y) := by
  have h : ∀ᶠ z in (B.space X).l, jet e (view i y) z.1 z.2 = changeX i (jet e y z.1 z.2) :=
    (eventually_all.mpr fun j =>
      (q.transformed_space j).value (q.transformed_regular j)).mono fun _ hi => funext hi
  refine ⟨q.transformed_regular,?_,?_⟩
  · intro j
    apply (q.transformed_time j).eq
    filter_upwards [q.slope,h] with z hz hj
    unfold LocalWave.velocity view at *
    rw [hj,change_rhs _ _ _ _ hz]
  · filter_upwards [q.slope,h] with z hz hj
    rw [hj]
    cases i <;> simp [view,changeX,change,hz]

end Flow

end
end Tidal.Leg
