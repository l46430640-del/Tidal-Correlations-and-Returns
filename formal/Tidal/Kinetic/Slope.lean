import Tidal.Kinetic.Function

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

theorem Critical.starts (h : Critical q) :
    profile q (-q) = 0 ∧ rate q (-q) = 0 := by
  have he : root (-q) = root q := by simp [root]
  have hd := root_pos h.loc
  refine ⟨?_,?_⟩
  · rw [profile,he,h.equ,mul_div_cancel_right₀ _ hd.ne']
    ring
  · rw [rate,he]
    linear_combination root q * root_sq h.loc - q * h.equ

theorem Critical.before (h : Critical q) (hl : -q ≤ x) (hu : x ≤ 0) : 0 ≤ rate q x := by
  have hm : MonotoneOn (rate q) (Icc (-q) x) := by
    apply increasing
    intro r hr
    have hx := hr.2.trans hu
    have hd : r ∈ Ioo (-1:ℝ) 1 := ⟨h.neg.1.trans_le hr.1,hx.trans_lt one_pos⟩
    refine ⟨_,drate hd q,add_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (by norm_num) hx) (root_pos hd).le) (mul_nonneg h.gap.le (arccos_nonneg _))⟩
  exact h.starts.2.symm.trans_le (hm (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl)

theorem sine (h : x ∈ Ioo (-1:ℝ) 1) : x*arccos x ≤ root x ∧ root x ≤ arccos x := by
  refine ⟨?_,by simpa only [sin_arccos,root] using sin_le (arccos_nonneg x)⟩
  rcases le_or_gt x 0 with hx|hx
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (arccos_nonneg _)).trans (root_pos h).le
  · have ht := le_tan (arccos_nonneg x) (arccos_lt_pi_div_two.mpr hx)
    rw [tan_arccos,le_div_iff₀ hx,mul_comm] at ht
    exact ht

theorem Critical.bounds (h : Critical q) (hl : -q ≤ x) (hu : x < 1) :
    0 ≤ slope q x ∧ slope q x ≤ 1/2 := by
  have hx : x ∈ Ioo (-1:ℝ) 1 := ⟨h.neg.1.trans_le hl,hu⟩
  have hp := root_pos hx
  have ha := sub_nonneg.mpr (sine hx).1
  refine ⟨div_nonneg ?_ (by positivity),?_⟩
  · rcases le_or_gt x 0 with hh|hh
    · exact h.before hl hh
    have hb : root x-x*arccos x ≤ root x^3 := by
      linarith only [mul_le_mul_of_nonneg_left (sine hx).2 hh.le,
        mul_le_mul_of_nonneg_right (show x^2 ≤ x from by nlinarith) hp.le,
        congrArg (root x * ·) (root_sq hx)]
    unfold rate
    linarith only [hb,mul_nonneg (sq_nonneg q) ha]
  · rw [slope,div_le_iff₀ (by positivity),rate]
    linarith only [mul_nonneg h.gap.le ha]

end
end Tidal.Kinetic
