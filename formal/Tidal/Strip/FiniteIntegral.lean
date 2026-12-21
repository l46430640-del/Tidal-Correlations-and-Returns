import Tidal.Strip.Window
import Tidal.Strip.Primitive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {a b : α → ℝ} {γ : ℝ} {u : α → X → ℂ}

namespace Window
variable (w : Window B b)
include w

theorem primitive_bound (ht : Time B g f)
    (hf : Control B R f)
    (hg : ∀ᶠ z in (B.base.space X).l, g (z.1,b z.1) z.2 = 0) :
    Bounds.Bounded (B.space X) (fun z => g z.1 z.2) := by
  obtain ⟨c,hc⟩ := hf.size
  have hm : Bounds.Bounded B.scale (fun z => B.base.size c z.1) :=
    ⟨c,.of_forall fun z => (Real.norm_of_nonneg (B.base.pos _ _).le).le⟩
  obtain ⟨d,hd⟩ := hm.mul (w.bound.sub (w.size.pull B.fst))
  obtain ⟨k,hk⟩ := Scale.uniform.mp (ht.and hc)
  refine ⟨d,?_⟩
  filter_upwards [Scale.lift X (B.fst.tends.eventually (during.mp hk)),
    Scale.lift X (B.fst.tends.eventually B.intervals),Scale.lift X B.on_time,
    Scale.lift X (B.fst.tends.eventually w.mem),Scale.lift X hd,
    (B.fst.space X).tends.eventually hg,B.scale.small X k]
    with z h hs ha hb he hz hx
  have ht' (t : ℝ) (h' : t ∈ B.times z.1.1) := h t h' z.2 hx
  have hm' := (convex_iff_ordConnected.mpr hs.some.connected).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => g (z.1.1,t) z.2) (f' := fun t => f (z.1.1,t) z.2)
    (C := B.base.size c z.1.1) (fun t h' => (ht' t h').1)
    (fun t h' => (ht' t h').2) hb ha
  change g (z.1.1,b z.1.1) z.2 = 0 at hz
  rw [hz,sub_zero] at hm'
  rw [norm_mul,Real.norm_of_nonneg (B.base.pos _ _).le] at he
  exact hm'.trans he

theorem primitive [FiniteDimensional ℂ X] (hf : Control B R f)
    (he : e ∈ R) (hen : ‖e‖ ≤ 1) :
    ∃ g, Control B R g ∧ Time B g f ∧ ∀ᶠ z in (B.base.space X).l, g (z.1,b z.1) z.2 = 0 := by
  let σ := factorAt b 1
  have hw : Weight B R σ := w.weight zero_lt_one
  obtain ⟨p,hp,hq,hr⟩ := (hw.fast.mul hf.mild).primitive he hen
  let g := fun (z : α × ℝ) (x : X) => (σ z.1)⁻¹ * p z x
  have ht : Time B g f := by
    apply ((Time.static (fun i (_ : X) => (σ i)⁻¹)).mul hq).point
    intro z x
    rw [zero_mul,zero_add,inv_mul_cancel_left₀ (hw.ne z.1)]
  have hb : ∀ᶠ z in (B.base.space X).l, g (z.1,b z.1) z.2 = 0 := by
    filter_upwards [((Band.at_time w.mem).space X).tends.eventually hr,
      Scale.lift X w.last] with z hz h
    have heq : p (z.1,b z.1) z.2 = 0 := hz h
    unfold g
    rw [heq,mul_zero]
  exact ⟨g,⟨(hw.fast.1.inv (.of_forall fun _ => hw.ne _)).mul hp.1,
    w.primitive_bound ht hf hb⟩,ht,hb⟩

end Window

end
end Tidal.Strip
