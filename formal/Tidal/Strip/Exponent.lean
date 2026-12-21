import Tidal.Strip.Trace

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {s : Scale α} {u v : α → X → ℂ} {a : α → ℝ} {δ : ℝ}

namespace Accurate

theorem exp_one (h : Accurate s R a u v) (ha : Late s a) :
    Accurate s R a (fun i x => Complex.exp (u i x - v i x)) (fun _ _ => 1) := by
  have hm := h.rapid.size
  have hs : Rapid s a (fun i x => Complex.exp (u i x - v i x) - 1) := by
    refine ⟨?_,?_⟩
    · exact h.rapid.diff.mono fun _ he => he.cexp.sub (differentiableAt_const _)
    · apply hm.product (ha.space X) (Bounds.Bounded.const _ (2:ℝ))
      filter_upwards [hm.small (ha.space X) 0] with z hz
      rw [Scale.zero] at hz
      rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_comm]
      exact Complex.norm_exp_sub_one_le hz
  refine ⟨⟨hs.tame ha,?_⟩,hs⟩
  filter_upwards [h.data.real] with z hz hx
  simp only [Complex.sub_im,Complex.exp_im,hz hx,Real.sin_zero,mul_zero,Complex.one_im,
    sub_zero]

theorem exponential (h : Accurate s R a u v) (ha : Late s a) {w : α → X → ℂ}
    (hw : Datum s R w)
    (he : ∀ᶠ z in (s.space X).l, Complex.exp (v z.1 z.2) = w z.1 z.2) :
    Accurate s R a (fun i x => Complex.exp (u i x)) w := by
  apply ((h.exp_one ha).left hw ha).congr
  filter_upwards [he] with z hz
  rw [← hz,mul_one,← Complex.exp_add,add_sub_cancel]

end Accurate

end
end Tidal.Strip
