import Tidal.Strip.Exponential

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}

abbrev Band.space (B : Band α) (X : Type*) [NormedAddCommGroup X] := B.scale.space X

def Regular (B : Band α) (R : Submodule ℝ X) (f : α × ℝ → X → ℂ) : Prop :=
  ∀ᶠ z in (B.space X).l, RegularAt (B.times z.1.1) R z.1.2 z.2 (fun t => f (z.1.1,t))

def Fast (B : Band α) (R : Submodule ℝ X) (f : α × ℝ → X → ℂ) : Prop :=
  Regular B R f ∧ Tiny (B.space X) (fun z => z.1.2) (fun z => f z.1 z.2)

namespace Regular

theorem diff (hf : Regular B R f) :
    ∀ᶠ z in (B.space X).l, DifferentiableAt ℂ (f z.1) z.2 :=
  Filter.Eventually.mono hf fun _ hi => hi.diff

theorem real (hf : Regular B R f) :
    ∀ᶠ z in (B.space X).l, z.2 ∈ R → (f z.1 z.2).im = 0 :=
  Filter.Eventually.mono hf fun _ hi => hi.real

theorem const {c : ℂ} (hc : c.im = 0) : Regular B R (fun _ _ => c) :=
  Filter.Eventually.of_forall fun _ => .const hc

theorem real_const (c : ℝ) : Regular B R (fun _ _ => (c:ℂ)) := const rfl

theorem add (hf : Regular B R f) (hg : Regular B R g) :
    Regular B R (fun z x => f z x + g z x) :=
  Filter.Eventually.mono (Filter.Eventually.and hf hg) fun _ h => h.1.add h.2

theorem sub (hf : Regular B R f) (hg : Regular B R g) :
    Regular B R (fun z x => f z x - g z x) :=
  Filter.Eventually.mono (Filter.Eventually.and hf hg) fun _ h => h.1.sub h.2

theorem neg (hf : Regular B R f) : Regular B R (fun z x => -f z x) :=
  Filter.Eventually.mono hf fun _ h => h.neg

theorem mul (hf : Regular B R f) (hg : Regular B R g) :
    Regular B R (fun z x => f z x * g z x) :=
  Filter.Eventually.mono (Filter.Eventually.and hf hg) fun _ h => h.1.mul h.2

theorem inv (hf : Regular B R f) (hne : ∀ᶠ z in (B.space X).l, f z.1 z.2 ≠ 0) :
    Regular B R (fun z x => (f z x)⁻¹) :=
  Filter.Eventually.mono (Filter.Eventually.and hf hne) fun _ h => h.1.inv h.2

theorem div (hf : Regular B R f) (hg : Regular B R g)
    (hne : ∀ᶠ z in (B.space X).l, g z.1 z.2 ≠ 0) :
    Regular B R (fun z x => f z x / g z x) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hne)

theorem pow (hf : Regular B R f) (n : ℕ) : Regular B R (fun z x => f z x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const rfl
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem exp (hf : Regular B R f) : Regular B R (fun z x => Complex.exp (f z x)) :=
  Filter.Eventually.mono hf fun _ h => h.exp

theorem time : Regular B R (fun z _ => (z.2:ℂ)) :=
  Filter.Eventually.of_forall fun _ =>
    ⟨(Complex.continuous_ofReal.comp continuous_fst).continuousWithinAt,
      differentiableAt_const _,fun _ => rfl⟩

theorem base {u : α → X → ℂ} (hu : Tame B.base u)
    (hr : ∀ᶠ z in (B.base.space X).l, z.2 ∈ R → (u z.1 z.2).im = 0) :
    Regular B R (fun z => u z.1) := by
  filter_upwards [(B.fst.space X).tends.eventually (hu.diff.and hr)] with z hz
  exact ⟨(hz.1.continuousAt.comp (x := (z.1.2,z.2)) continuousAt_snd).continuousWithinAt,
    hz.1,hz.2⟩

end Regular

theorem Fast.rapid (hf : Fast B R f) : Rapid B.scale Prod.snd f :=
  ⟨hf.1.diff,hf.2⟩

theorem Fast.tame (hf : Fast B R f) : Tame B.scale f := hf.rapid.tame B.late

end
end Tidal.Strip
