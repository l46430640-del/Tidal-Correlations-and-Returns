import Tidal.Leg.Orient
import Tidal.LocalWave.Potential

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

/-- Transport from a constrained physical slice to the entire earlier
band. The trace at the given end is exact. -/
structure Passage (B : Band α) (R : Submodule ℝ X) (e : X) (i : Bool) (b : α → ℝ)
    (y : α × ℝ → X → State) (t : α → X → State) (u : α × ℝ → X → State) : Prop where
  exact : LocalWave.Exact B R e u
  last : ∀ᶠ z in (B.base.space X).l, fields u b z.1 z.2 = t z.1 z.2
  error : ∀ j, Fast B R (fun z x => u z x j - view i y z x j)
  states : ∀ j, Control B R (fun z x => u z x j)
  inverse : Control B R (fun z x => LocalWave.invn (u z x))
  flux : Control B R (LocalWave.flux u)

namespace Comparison
variable (q : Comparison B R e i y) (w : Window B b)
include q

theorem other : Control B R (fun z x => LocalWave.other z.2 (view i y z x)) := by
  cases i with
  | false => exact q.off.control.point fun _ _ => (change_radiation _ _).1.symm
  | true => exact q.length.point fun _ _ => (change_radiation _ _).2.2.1.symm

theorem factors (h : ∀ j, Fast B R (fun z x => u z x j - view i y z x j)) :
    Control B R (fun z x => LocalWave.invn (u z x)) ∧
    Control B R (fun z x => LocalWave.other z.2 (u z x)) := by
  constructor
  · apply (q.invn.mul (h .l).neg.exp_control).point
    intro z x
    simp only [I,LocalWave.invn,view,change,← Complex.exp_add]
    congr 1
    ring
  · have hd := (Mild.const (c := -2) (by simp)).mul_fast (h .f)
    apply (q.other.mul hd.exp_control).point
    intro z x
    unfold LocalWave.other
    rw [← Complex.exp_add]
    congr 1
    ring

include w

theorem transport [FiniteDimensional ℂ X] (he : e ∈ R) (hen : ‖e‖ ≤ 1)
    (hr : Match B.base R b t (fields (view i y) b)) (ht : Valid B.base e t) :
    ∃ u, Passage B R e i b y t u := by
  obtain ⟨v,hv,hb,hd⟩ := q.produce w he hen (input_match hr) (input_slope i b ht)
  have hb' := physical_last hb
  have hh := ht.congr (hb'.mono fun _ h => h.symm)
  have hx := hv.physical.exact_of_slice he w.mem (Filter.Eventually.mono hh fun _ h => h.2)
  have ha := physical_error (i := i) hd
  have hc (j : Slot) : Control B R (fun z x => view i v z x j) :=
    ((ha j).control.add (q.physical w j)).point fun _ _ => sub_add_cancel _ _
  obtain ⟨hn,hp⟩ := q.factors ha
  exact ⟨view i v,hx,hb',ha,hc,hn,(hp.mul hn).mul (hc .m)⟩

end Comparison

theorem Passage.slice (h : Passage B R e i b y t u) (ha : ∀ᶠ z in B.base.l, a z ∈ B.times z) :
    Match B.base R a (fields u a) (fields (view i y) a) :=
  fun j => .slice (h.error j) ha

theorem Passage.derivatives [FiniteDimensional ℂ X] (h : Passage B R e i b y t u)
    (he : e ∈ R) (j : Slot) (n : ℕ) :
    Fast B R (fun z => (Jets.D e)^[n] (fun x => u z x j - view i y z x j)) :=
  (h.error j).iterate he n

end
end Tidal.Leg
