import Tidal.Section.Borel
import Mathlib.MeasureTheory.Measure.Hausdorff

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical NNReal ENNReal

/-! The distortion statement holds for outer length, so the
test set need not be closed, measurable or an interval. -/

variable {S : Set ℝ} {K : ℝ} {f : ℝ → ℝ}

theorem length_upper (hK : 0 ≤ K)
    (h : ∀ x ∈ S, ∀ y ∈ S, |f x-f y| ≤ K*|x-y|) :
    volume (f '' S) ≤ ENNReal.ofReal K * volume S := by
  have hl : LipschitzOnWith K.toNNReal f S := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal K hK]
    exact h x hx y hy
  have hh := hl.hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num)
  rw [ENNReal.ofReal]
  simpa only [hausdorffMeasure_real,ENNReal.rpow_one]
    using hh

theorem length_lower (hK : 0 < K)
    (h : ∀ x ∈ S, ∀ y ∈ S, K*|x-y| ≤ |f x-f y|) :
    ENNReal.ofReal K * volume S ≤ volume (f '' S) := by
  have hi : InjOn f S := by
    intro x hx y hy he
    have hb := h x hx y hy
    rw [he,sub_self,abs_zero] at hb
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hb hK))
  have hu : volume S ≤ ENNReal.ofReal (1/K) * volume (f '' S) := by
    have hb : volume (Function.invFunOn f S '' (f '' S)) ≤ _ :=
      length_upper (one_div_pos.mpr hK).le (S := f '' S) (f := Function.invFunOn f S) (by
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        rw [hi.leftInvOn_invFunOn hx,hi.leftInvOn_invFunOn hy,one_div,
          le_inv_mul_iff₀ hK]
        exact h x hx y hy)
    rwa [hi.invFunOn_image Subset.rfl] at hb
  apply (mul_le_mul_right hu _).trans
  rw [← mul_assoc,← ENNReal.ofReal_mul hK.le,mul_one_div_cancel hK.ne',ENNReal.ofReal_one,one_mul]

open Selection (z)

theorem Late.distortion {c C α ν σ : ℝ} {u : Base}
    (h : Late c C α ν (u 0)) (hc : 0 < c) (hC : 0 < C)
    (hs : σ = 1 ∨ σ = -1) (hS : S ⊆ sheet c C σ u) :
    let ε := 3*exp (-Xi (u 0))
    ENNReal.ofReal (1-ε)*volume S ≤ volume ((log ∘ z u) '' S) ∧
    volume ((log ∘ z u) '' S) ≤ ENNReal.ofReal (1+ε)*volume S := by
  have hb (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) :
      let D := |log (z u x)-log (z u y)|
      abs (D - |x-y|) ≤ 3*exp (-Xi (u 0))*|x-y| := by
    have he := h.isometry hc hC hs (hS hy) (hS hx)
    have hm := abs_abs_sub_abs_le_abs_sub (log (z u x)-log (z u y)) (-(σ*(x-y)))
    rw [abs_neg,abs_mul,show |σ|=1 by rcases hs with rfl|rfl <;> norm_num,one_mul,
      sub_neg_eq_add] at hm
    exact hm.trans he
  constructor
  · apply length_lower (by linarith [(h.grow _ le_rfl).tiny])
    intro x hx y hy
    simp only [Function.comp_apply]
    linarith only [(abs_le.mp (hb x hx y hy)).1]
  · apply length_upper (by positivity)
    intro x hx y hy
    simp only [Function.comp_apply]
    linarith only [(abs_le.mp (hb x hx y hy)).2]

end
end Tidal.Section
