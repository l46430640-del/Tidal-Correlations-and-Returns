import Tidal.Kinetic.Constant

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

variable {f g : ℝ → ℝ} {a b : ℝ}

/-- A lower support suffices because only the maximum at the *left*
of a point is tested. No differentiation of the clipped function
at the join or at a zero of the radius is needed. -/
theorem support (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hs : ∀ t ∈ Icc a b, ∃ (G : ℝ → ℝ) (z : ℝ), G t = f t ∧
      (∀ u ∈ Icc a b, G u ≤ f u) ∧ HasDerivAt G z t ∧ z ≤ 0) :
    f b ≤ f a := by
  by_contra! h
  have hl : a < b := hab.lt_of_ne (fun he => (congrArg f he).not_lt h)
  let ε := (f b-f a)/(2*(b-a))
  have he : 0 < ε := div_pos (sub_pos.mpr h) (mul_pos two_pos (sub_pos.mpr hl))
  have hh : f a-ε*a < f b-ε*b := by
    have hp : ε*(2*(b-a)) = f b-f a :=
      div_mul_cancel₀ _ (mul_pos two_pos (sub_pos.mpr hl)).ne'
    linarith only [hp,h]
  let F := fun t => f t-ε*t
  have hc : ContinuousOn F (Icc a b) :=
    hf.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  have hv : a < t := ht.1.lt_of_ne (by
    rintro rfl
    exact hh.not_ge (hm (right_mem_Icc.mpr hab)))
  obtain ⟨G,z,hG,hg,hd,hz⟩ := hs t ht
  have hd' := hd.sub ((hasDerivAt_id' t).const_mul ε)
  have hp : 0 ≤ z-ε*1 := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd').1
    filter_upwards [Ioo_mem_nhdsLT hv] with u hu
    have hu' : u ∈ Icc a b := ⟨hu.1.le,hu.2.le.trans ht.2⟩
    rw [slope_comm,slope_nonneg_iff_of_le hu.2.le]
    change G u-ε*u ≤ G t-ε*t
    rw [hG]
    exact (sub_le_sub (hg u hu') le_rfl).trans (hm hu')
  linarith only [hp,hz,he]

end
end Tidal.Kinetic
