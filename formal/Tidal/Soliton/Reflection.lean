import Tidal.Soliton.Update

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
variable {j : α → X → ℂ} {t : α → X → State}

def Parameters.slice (p : Parameters α X) (i : Bool) (e : X) (a : α → ℝ) :=
  fields (Leg.view i (p.edge i false e)) a

def Next (s : Scale α) (e : X) (p : Parameters α X) (j : α → X → ℂ) :=
  ∀ᶠ z in (s.space X).l, j z.1 z.2 = p.o z.1 z.2 + Jets.D e (p.jump true z.1) z.2

/-- All inequalities in this certificate are evaluated only on the
central real line. -/
structure Reflection (B : Band α) (R : Submodule ℝ X) (i : Bool)
    (p : Parameters α X) (a b : α → ℝ) (δ : ℝ) : Prop where
  window : Window B b
  data : Good B.base R p
  clear : Clear B i p δ
  left : Tail B p.phase a false δ
  right : Tail B p.phase b true δ

namespace Reflection
variable (q : Reflection B R i p a b δ)
include q

theorem left_match [FiniteDimensional ℂ X] (he : e ∈ R) :
    Match B.base R a (fields (Leg.view i (p.profile i e)) a) (p.slice i e a) :=
  physical_match (q.data.asymptote q.window.bound q.left he i) i

theorem right_match [FiniteDimensional ℂ X] (he : e ∈ R) (hj : Next B.base e p j) :
    Match B.base R b (fields (Leg.view i (p.profile i e)) b)
      ((p.step i j).slice (!i) e b) := by
  apply (physical_match (q.data.asymptote q.window.bound q.right he i) i).trans _ q.window.late
  apply LocalWave.Match.of_eq
  filter_upwards [hj] with z hz
  exact p.exchange i j (z := (z.1,b z.1)) (x := z.2) (e := e) hz

theorem backward [FiniteDimensional ℂ X] (he : e ∈ R) (hen : ‖e‖ ≤ 1)
    (hj : Next B.base e p j) (ht : LocalWave.Valid B.base e t)
    (hm : Match B.base R b t ((p.step i j).slice (!i) e b)) :
    ∃ u, Leg.Passage B R e i b (p.profile i e) t u ∧
      Match B.base R a (fields u a) (p.slice i e a) := by
  have h := q.data.comparison q.window.bound he q.left.pos q.clear
  have hr := hm.trans (q.right_match he hj).symm q.window.late
  obtain ⟨u,hu⟩ := h.transport q.window he hen hr ht
  exact ⟨u,hu,(hu.slice q.left.mem).trans (q.left_match he) q.left.late⟩

end Reflection

end
end Tidal.Soliton
