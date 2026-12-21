import Tidal.Strip.Moderate

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}

def Mild (B : Band α) (R : Submodule ℝ X) (f : α × ℝ → X → ℂ) : Prop :=
  Regular B R f ∧ Moderate (B.space X) (fun z => z.1.2) (fun z => f z.1 z.2)

namespace Mild

theorem of_bound (hf : Regular B R f)
    (hb : Bounds.Bounded (B.space X) (fun z => f z.1 z.2)) : Mild B R f :=
  ⟨hf,Moderate.of_bound hb (B.late.space X)⟩

theorem const {c : ℂ} (hc : c.im = 0) : Mild B R (fun _ _ => c) :=
  of_bound (.const hc) (.const _ c)

theorem time : Mild B R (fun z _ => (z.2:ℂ)) :=
  ⟨.time,Moderate.time (B.late.space X)⟩

theorem add (hf : Mild B R f) (hg : Mild B R g) : Mild B R (fun z x => f z x + g z x) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2 (B.late.space X)⟩

theorem neg (hf : Mild B R f) : Mild B R (fun z x => -f z x) :=
  ⟨hf.1.neg,hf.2.neg⟩

theorem sub (hf : Mild B R f) (hg : Mild B R g) : Mild B R (fun z x => f z x - g z x) :=
  ⟨hf.1.sub hg.1,hf.2.sub hg.2 (B.late.space X)⟩

theorem mul (hf : Mild B R f) (hg : Mild B R g) : Mild B R (fun z x => f z x * g z x) :=
  ⟨hf.1.mul hg.1,hf.2.mul hg.2⟩

theorem pow (hf : Mild B R f) (n : ℕ) : Mild B R (fun z x => f z x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const rfl
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem div (hf : Mild B R f) {c : ℂ} (hc : c.im = 0) :
    Mild B R (fun z x => f z x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul
    (Mild.const (c := c⁻¹) (by simp [Complex.inv_im,hc]))

theorem exp (hf : Regular B R f) (h : ∃ C : ℝ, ∀ᶠ z in (B.space X).l,
    (f z.1 z.2).re ≤ C) : Mild B R (fun z x => Complex.exp (f z x)) := by
  obtain ⟨C,hC⟩ := h
  refine of_bound hf.exp ((Bounds.Bounded.const _ (Complex.exp (C:ℂ))).mono ?_)
  filter_upwards [hC] with z hz
  rw [Complex.norm_exp,Complex.norm_exp,Complex.ofReal_re]
  exact Real.exp_le_exp.mpr hz

theorem base {u : α → X → ℂ} (hu : Tame B.base u)
    (hr : ∀ᶠ z in (B.base.space X).l, z.2 ∈ R → (u z.1 z.2).im = 0) :
    Mild B R (fun z => u z.1) :=
  of_bound (Regular.base hu hr) (hu.pull B.fst).size

end Mild

namespace Fast

theorem mild (hf : Fast B R f) : Mild B R f :=
  .of_bound hf.1 hf.tame.size

theorem zero : Fast B R (fun _ _ => 0) := ⟨.const rfl,Tiny.zero _ _⟩

theorem neg (hf : Fast B R f) : Fast B R (fun z x => -f z x) :=
  ⟨hf.1.neg,hf.2.neg⟩

theorem add (hf : Fast B R f) (hg : Fast B R g) : Fast B R (fun z x => f z x + g z x) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2 (B.late.space X)⟩

theorem sub (hf : Fast B R f) (hg : Fast B R g) : Fast B R (fun z x => f z x - g z x) :=
  ⟨hf.1.sub hg.1,hf.2.sub hg.2 (B.late.space X)⟩

theorem mul (hf : Fast B R f) (hg : Mild B R g) : Fast B R (fun z x => f z x * g z x) :=
  ⟨hf.1.mul hg.1,hg.2.product hf.2 (.of_forall fun _ => norm_mul_le _ _)⟩

theorem div (hf : Fast B R f) {c : ℂ} (hc : c.im = 0) :
    Fast B R (fun z x => f z x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul
    (Mild.const (c := c⁻¹) (by simp [Complex.inv_im,hc]))

theorem exp (hf : Regular B R f) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ z in (B.space X).l, (f z.1 z.2).re ≤ -c*z.1.2) :
    Fast B R (fun z x => Complex.exp (f z x)) :=
  ⟨hf.exp,c,hc,h.mono fun _ hz => by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hz⟩

end Fast

theorem Mild.mul_fast (hf : Mild B R f) (hg : Fast B R g) :
    Fast B R (fun z x => f z x * g z x) := by
  simpa only [mul_comm] using hg.mul hf

end
end Tidal.Strip
