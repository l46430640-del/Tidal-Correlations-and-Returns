import Tidal.Leg.Comparison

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

def amount (b : α → ℝ) (σ : α → ℂ) (y : α × ℝ → X → State)
    (t : α → X → State) (a : α) (x : X) :=
  offset (σ a) (b a) (fields y b a x) (t a x)

namespace Comparison
variable (q : Comparison B R e i y) (w : Window B b)
include q w

theorem initial (hw : Weight B R σ) (h : ∀ j, Fast B R (fun z x =>
    (t z.1 x j - fields y b z.1 x j) / σ z.1 ^ 3)) (j : Slot) :
    Datum B.base R (fun a x => amount b σ y t a x j) := by
  have hf : Fast B R (fun z x => amount b σ y t z.1 x j) := by
    have hv : Mild B R (fun z x => fields y b z.1 x .w) :=
      ((q.state .w).at_time w.mem).mild
    have hk : Mild B R (fun z x => K (fields y b z.1 x)) := (q.acc.at_time w.mem).mild
    have he : Mild B R (fun z x => (energy (fields y b z.1 x))⁻¹) :=
      (q.inverse.at_time w.mem).mild
    have ht : Mild B R (fun z _ => (b z.1:ℂ)) := (Datum.fixed w.size).mild
    have hn (a : Slot) : Fast B R (fun z x =>
        (t z.1 x a - fields y b z.1 x a) / σ z.1 ^ 2) := Frame.relax hw (h a)
    cases j with
    | w =>
      apply (((hv.mul_fast (hn .w)).sub (hk.mul_fast (hn .f))).mul he).point
      intro z x
      simp only [amount,offset]
      ring
    | f =>
      have hc := (Mild.const (c := 1) rfl).sub (ht.mul hv)
      have hg := hv.add (ht.mul hk)
      apply (((hc.mul_fast (hn .w)).add (hg.mul_fast (hn .f))).mul he).point
      intro z x
      simp only [amount,offset]
      ring
    | l => exact h .l
    | m => exact h .m
    | d => exact Frame.reduce hw (h .d)
    | s => exact Frame.reduce hw (h .s)
    | p => exact Frame.reduce hw (h .p)
  exact (hf.at_time w.mem).1

theorem prepare [FiniteDimensional ℂ X] (he : e ∈ R)
    (hr : Match B.base R b t (fields y b)) :
    ∃ σ, Frame B R σ y (jet e y) (idealDerivative e y) ∧
      ∀ j, Datum B.base R (fun a x => amount b σ y t a x j) := by
  have h := eventually_all.mpr fun j => w.amplify ((hr j).lift w)
  obtain ⟨γ,hf,hd⟩ := ((q.frame w he).and h).exists
  exact ⟨factorAt b γ,hf,q.initial w hf.weight hd⟩

theorem produce [FiniteDimensional ℂ X] (he : e ∈ R) (hen : ‖e‖ ≤ 1)
    (hr : Match B.base R b t (fields y b))
    (hs : ∀ᶠ z in (B.base.space X).l, dx e t z.1 z.2 .f = t z.1 z.2 .s) :
    ∃ u, Flow B R e i u ∧ (∀ᶠ z in (B.base.space X).l, fields u b z.1 z.2 = t z.1 z.2) ∧
      ∀ j, Fast B R (fun z x => u z x j - y z x j) := by
  obtain ⟨σ,hσ,hη⟩ := q.prepare w he hr
  obtain ⟨v,hv,hb⟩ := hσ.solve (η := amount b σ y t) he hen hη w.last i
  have ht : ∀ᶠ z in (B.base.space X).l, fields (rebuild σ y v) b z.1 z.2 = t z.1 z.2 := by
    filter_upwards [hb,((Band.at_time w.mem).space X).tends.eventually q.ne] with z h₁ h₂
    unfold fields rebuild
    rw [h₁]
    exact align (hσ.weight.ne _) _ _ _ h₂
  refine ⟨rebuild σ y v,hv.flow q.orbit q.ne he w.mem ?_,ht,hσ.close hv.mild⟩
  filter_upwards [LocalWave.dx_eq e ht,ht,hs] with z hd hv' h
  exact (congrFun hd .f).trans (h.trans (congrFun hv' .s).symm)

end Comparison

end
end Tidal.Leg
