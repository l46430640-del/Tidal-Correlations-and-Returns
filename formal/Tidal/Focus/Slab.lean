import Tidal.Focus.Estimates

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}

theorem section_mean (x : V) {i j : I} (h : (i:ℝ) < j) :
    ∃ z : I, (i:ℝ) < z ∧ (z:ℝ) < j ∧
      integral x j - integral x i = ((j:ℝ)-i)*x z := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (extend (integral x)) (extend x) h
    (continuous_extend _).continuousOn fun t ht =>
      (primitive x) t ⟨i.2.1.trans_lt ht.1,ht.2.trans_le j.2.2⟩
  rw [Volterra.extend_eq,Volterra.extend_eq] at he
  let p : I := ⟨z,le_trans i.2.1 hz.1.le,hz.2.le.trans j.2.2⟩
  refine ⟨p,hz.1,hz.2,?_⟩
  rw [← Volterra.extend_eq x p]
  exact (mul_div_cancel₀ _ (sub_pos.mpr h).ne').symm.trans
    (congrArg (((j:ℝ)-i)*·) he.symm)

theorem lower (x : V) (h : ∀ t, 0 ≤ x t) (i : I) (hi : 0 < (i:ℝ))
    (hh : ∀ j : I, (j:ℝ) < i → a ≤ x j) :
    (i:ℝ)*a ≤ total x := by
  obtain ⟨y,_,hy,he⟩ := section_mean x (i := 0) (j := i) hi
  rw [starts,sub_zero,show ((0:I):ℝ) = 0 from rfl,sub_zero] at he
  apply le_trans ((mul_le_mul_of_nonneg_left (hh y hy) hi.le).trans_eq he.symm)
  rcases i.2.2.eq_or_lt with hv|hv
  · rw [show i = 1 from Subtype.ext hv]
    exact le_rfl
  obtain ⟨z,_,_,hz⟩ := section_mean x (i := i) (j := 1) hv
  apply sub_nonneg.mp
  rw [total,hz]
  exact mul_nonneg (sub_nonneg.mpr hv.le) (h z)

theorem upper (x : V) {i : I} (hi : d*(i:ℝ) ≤ b) (hd : 0 < d) (hb : 0 < b)
    (h : ∀ j : I, d*(j:ℝ) ≤ b → k*b*x j ≤ d) :
    k*integral x i ≤ 1 := by
  rcases i.2.1.eq_or_lt with he|he
  · rw [show i = 0 from Subtype.ext he.symm,starts,mul_zero]
    exact zero_le_one
  obtain ⟨j,_,hj,hh⟩ := section_mean x (i := 0) (j := i) he
  rw [starts,sub_zero,show ((0:I):ℝ) = 0 from rfl,sub_zero] at hh
  have hu := h j ((mul_le_mul_of_nonneg_left hj.le hd.le).trans hi)
  rw [hh]
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_left hu he.le,hi]

end
end Tidal.Focus
