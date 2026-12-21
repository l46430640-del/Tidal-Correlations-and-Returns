import Tidal.Strip.Extend

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {σ : α → ℂ} {u v a b : α × ℝ → X → ℂ}

theorem Fast.point (h : Fast B R f) (he : ∀ z x, f z x = g z x) : Fast B R g :=
  (funext fun z => funext (he z)) ▸ h

theorem Mild.point (h : Mild B R f) (he : ∀ z x, f z x = g z x) : Mild B R g :=
  (funext fun z => funext (he z)) ▸ h

theorem Mild.quot (h : Mild B R f) (hg : Mild B R (fun z x => (g z x)⁻¹)) :
    Mild B R (fun z x => f z x / g z x) := by
  simpa only [div_eq_mul_inv] using h.mul hg

theorem Fast.quot (h : Fast B R f) (hg : Mild B R (fun z x => (g z x)⁻¹)) :
    Fast B R (fun z x => f z x / g z x) := by
  simpa only [div_eq_mul_inv] using h.mul hg

theorem Fast.square (h : Fast B R f) : Fast B R (fun z x => f z x ^ 2) := by
  simpa only [pow_two] using h.mul h.mild

structure Weight (B : Band α) (R : Submodule ℝ X) (σ : α → ℂ) : Prop where
  ne : ∀ i, σ i ≠ 0
  fast : Fast B R (fun z _ => σ z.1)

/-- First variation with exponentially small normalized error.
All bounds hold jointly in space, time and the auxiliary parameters. -/
structure Variation (B : Band α) (R : Submodule ℝ X) (σ : α → ℂ)
    (f u a : α × ℝ → X → ℂ) : Prop where
  weight : Weight B R σ
  base : Mild B R f
  coeff : Mild B R a
  error : Fast B R (fun z x => (u z x - f z x) / (σ z.1)^2 - a z x)

namespace Weight

theorem first {ι : Type*} [Fintype ι] (h : Weight B R σ) :
    Weight B (R.prod (realVec ι)) σ := ⟨h.ne,h.fast.first⟩

theorem shift (h : Weight B R σ) (hf : Mild B R f) (ha : Mild B R a) :
    Variation B R σ f (fun z x => f z x + (σ z.1)^2 * a z x) a := by
  refine ⟨h,hf,ha,Fast.zero.point ?_⟩
  intro z x
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (pow_ne_zero 2 (h.ne _)),sub_self]

theorem higher (h : Weight B R σ) (hf : Mild B R f) (ha : Mild B R a) :
    Variation B R σ f (fun z x => f z x + (σ z.1)^3 * a z x) (fun _ _ => 0) := by
  refine ⟨h,hf,.const rfl,(h.fast.mul ha).point ?_⟩
  intro z x
  have hσ := h.ne z.1
  field_simp
  ring

theorem constant (h : Weight B R σ) (hf : Mild B R f) :
    Variation B R σ f f (fun _ _ => 0) :=
  ⟨h,hf,.const rfl,Fast.zero.point fun _ _ => by simp⟩

end Weight

namespace Variation

theorem slope (h : Variation B R σ f u a) :
    Mild B R (fun z x => (u z x - f z x) / (σ z.1)^2) :=
  (h.error.mild.add h.coeff).point fun _ _ => sub_add_cancel _ _

theorem small (h : Variation B R σ f u a) :
    Fast B R (fun z x => (u z x - f z x) / σ z.1) := by
  apply (h.weight.fast.mul h.slope).point
  intro z x
  have hn := h.weight.ne z.1
  field_simp

theorem change (h : Variation B R σ f u a) :
    Fast B R (fun z x => u z x - f z x) := by
  apply (h.weight.fast.square.mul h.slope).point
  intro z x
  exact mul_div_cancel₀ _ (pow_ne_zero _ (h.weight.ne z.1))

theorem mild (h : Variation B R σ f u a) : Mild B R u :=
  (h.change.mild.add h.base).point fun _ _ => sub_add_cancel _ _

theorem sub (h : Variation B R σ f u a) (k : Variation B R σ g v b) :
    Variation B R σ (fun z x => f z x - g z x) (fun z x => u z x - v z x)
      (fun z x => a z x - b z x) :=
  ⟨h.weight,h.base.sub k.base,h.coeff.sub k.coeff,
    (h.error.sub k.error).point fun _ _ => by ring⟩

theorem add (h : Variation B R σ f u a) (k : Variation B R σ g v b) :
    Variation B R σ (fun z x => f z x + g z x) (fun z x => u z x + v z x)
      (fun z x => a z x + b z x) :=
  ⟨h.weight,h.base.add k.base,h.coeff.add k.coeff,
    (h.error.add k.error).point fun _ _ => by ring⟩

theorem mul (h : Variation B R σ f u a) (k : Variation B R σ g v b) :
    Variation B R σ (fun z x => f z x * g z x) (fun z x => u z x * v z x)
      (fun z x => a z x * g z x + f z x * b z x) := by
  refine ⟨h.weight,h.base.mul k.base,(h.coeff.mul k.base).add (h.base.mul k.coeff),?_⟩
  apply (((h.error.mul k.base).add (h.base.mul_fast k.error)).add
    (h.change.mul k.slope)).point
  intro z x
  ring

theorem left (h : Variation B R σ f u a) {c : ℂ} (hc : c.im = 0) :
    Variation B R σ (fun z x => c * f z x) (fun z x => c * u z x)
      (fun z x => c * a z x) := by
  simpa only [zero_mul,zero_add] using
    (h.weight.constant (Mild.const (c := c) hc)).mul h

theorem square (h : Variation B R σ f u a) :
    Variation B R σ (fun z x => f z x ^ 2) (fun z x => u z x ^ 2)
      (fun z x => a z x * f z x + f z x * a z x) := by
  simpa only [pow_two] using h.mul h

end Variation

end
end Tidal.Strip
