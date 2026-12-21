import Tidal.Strip.Variation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {σ : α → ℂ} {u v a b : α × ℝ → X → ℂ}

namespace Variation

theorem neg (h : Variation B R σ f u a) :
    Variation B R σ (fun z x => -f z x) (fun z x => -u z x)
      (fun z x => -a z x) :=
  ⟨h.weight,h.base.neg,h.coeff.neg,h.error.neg.point fun _ _ => by ring⟩

theorem remainder (h : Variation B R σ f u a) :
    Fast B R (fun z x =>
      (Complex.exp (u z x - f z x) - 1 - (u z x - f z x)) / (σ z.1)^2) := by
  have hw := h.weight.fast
  refine ⟨((h.change.1.exp.sub (Regular.const rfl)).sub h.change.1).div (hw.1.pow 2)
    (.of_forall fun z => pow_ne_zero _ (h.weight.ne _)),?_⟩
  apply (h.change.mul h.slope).2.mono
  filter_upwards [h.change.small zero_lt_one] with z hz
  rw [norm_div,norm_mul,norm_div,← mul_div_assoc,← pow_two]
  exact div_le_div_of_nonneg_right (Complex.norm_exp_sub_one_sub_id_le hz) (norm_nonneg _)

theorem exp (h : Variation B R σ f u a) (he : Mild B R (fun z x => Complex.exp (f z x))) :
    Variation B R σ (fun z x => Complex.exp (f z x)) (fun z x => Complex.exp (u z x))
      (fun z x => Complex.exp (f z x) * a z x) := by
  refine ⟨h.weight,he,he.mul h.coeff,?_⟩
  apply (he.mul_fast (h.remainder.add h.error)).point
  intro z x
  have hx : Complex.exp (u z x) = Complex.exp (f z x) * Complex.exp (u z x - f z x) := by
    rw [← Complex.exp_add,add_sub_cancel]
  conv_rhs => rw [hx]
  ring

end Variation

end
end Tidal.Strip
