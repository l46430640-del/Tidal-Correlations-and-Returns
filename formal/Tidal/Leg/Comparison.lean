import Tidal.Leg.Recover
import Tidal.LocalWave.Slice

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

/-- Directly verifiable hypotheses on the ideal profile. The energy
lower bound is needed only at the centre of the joint disk. -/
structure Comparison (B : Band α) (R : Submodule ℝ X) (e : X) (i : Bool)
    (y : α × ℝ → X → State) : Prop where
  state : ∀ j, Control B R (fun z x => y z x j)
  length : Control B R (fun z x => main (y z x))
  invn : Control B R (fun z x => I (y z x))
  nonzero : Away B.scale (fun z => energy (y z 0))
  off : Fast B R (fun z x => inactive z.2 (y z x))
  twist : Fast B R (fun z x => LocalWave.twist (y z x))
  orbit : Orbit B i y (jet e y)

theorem area_small : Fast B R (fun z _ => LocalWave.area z.2) := by
  apply Fast.exp ((Regular.const (c := -2) (by simp)).mul Regular.time) (by norm_num : (0:ℝ) < 2)
  exact .of_forall fun _ => by simp

namespace Comparison
variable (q : Comparison B R e i y) (w : Window B b)
include q

theorem acc : Control B R (fun z x => K (y z x)) :=
  (q.length.mul (q.invn.pow 2)).mul ((q.state .m).pow 2)

theorem conserved : Control B R (fun z x => energy (y z x)) :=
  ((q.state .w).pow 2).add q.acc

theorem inverse : Control B R (fun z x => (energy (y z x))⁻¹) :=
  q.conserved.inv q.nonzero

theorem ne : ∀ᶠ z in (B.space X).l, energy (y z.1 z.2) ≠ 0 :=
  (q.conserved.tame.apart q.nonzero).ne

include w

theorem physical (j : Slot) : Control B R (fun z x => view i y z x j) := by
  cases i <;> cases j <;> simp only [view,change,Bool.false_eq_true,if_false,if_true]
  all_goals first
    | exact q.state _
    | exact (q.state _).neg
    | exact (q.state .w).sub (Control.const (c := 1) rfl)
    | exact (q.state .f).sub (Control.time w.bound)

theorem frame [FiniteDimensional ℂ X] (he : e ∈ R) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), Frame B R (factorAt b γ) y (jet e y) (idealDerivative e y) := by
  filter_upwards [self_mem_nhdsWithin,w.amplify (area_small (X := X) (R := R)),
    w.amplify q.off,w.amplify q.twist] with γ hγ h₁ h₂ h₃
  exact ⟨w.weight hγ,fun j => (q.state j).mild,fun j => ((q.state j).spatial he).mild,
    (q.acc.spatial he).mild,q.length.mild,q.invn.mild,q.inverse.mild,h₁,h₂,h₃⟩

end Comparison

end
end Tidal.Leg
