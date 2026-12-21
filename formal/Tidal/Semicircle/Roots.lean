import Tidal.Surge.Ratio

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Semicircle
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u v x y c s a b η d H W θ : ℝ}

/-! The two rates of the transverse block are monotone in the original
units. This controls the eigenvalues without dividing by their gap. -/

def gap (o : Orbit) (t : ℝ) := √(o.h t^2-o.e t)
def upper (o : Orbit) (t : ℝ) := (o.h t+gap o t)/2
def lower (o : Orbit) (t : ℝ) := (o.h t-gap o t)/2

theorem positive (ht : o.a ≤ t) : 0 < gap o t :=
  sqrt_pos.mpr (sub_pos.mpr (o.e_lt ht))

theorem gap_sq (ht : o.a ≤ t) : gap o t^2 = o.h t^2-o.e t :=
  sq_sqrt (sub_nonneg.mpr (o.e_lt ht).le)

theorem roots (ht : o.a ≤ t) :
    0 < lower o t ∧ lower o t < o.n t ∧ o.n t < upper o t ∧
      upper o t+lower o t = o.h t ∧ 4*upper o t*lower o t = o.e t := by
  have h := gap_sq ht
  have h₁ : gap o t < o.h t := (sqrt_lt' (o.hpos ht)).mpr
    (sub_lt_self _ (Surge.positive ht))
  have h₂ : |o.h t-2*o.n t| < gap o t := by
    apply lt_of_pow_lt_pow_left₀ 2 (positive ht).le
    rw [sq_abs]
    linarith only [o.constraint ht,o.φpos ht,h]
  unfold upper lower
  obtain ⟨hu,hl⟩ := abs_lt.mp h₂
  constructor
  · linarith only [h₁]
  exact ⟨by linarith only [hl],by linarith only [hu],by ring,by linarith only [h]⟩

theorem derivative (ht : o.a ≤ t) :
    HasDerivAt (gap o) ((2*o.n t-o.h t)*o.j t^2/(2*gap o t)) t := by
  apply ((((o.dh ht).pow 2).sub (o.de ht)).sqrt (sub_pos.mpr (o.e_lt ht)).ne').congr_deriv
  simp only [gap,Pi.sub_apply,Pi.pow_apply]
  ring

theorem slopes (ht : o.a ≤ t) :
    HasDerivAt (upper o) (-(upper o t-o.n t)*o.j t^2/(2*gap o t)) t ∧
    HasDerivAt (lower o) (-(o.n t-lower o t)*o.j t^2/(2*gap o t)) t := by
  have h := positive ht
  constructor
  · apply (((o.dh ht).add (derivative ht)).div_const 2).congr_deriv
    unfold upper
    field_simp
    ring
  apply (((o.dh ht).sub (derivative ht)).div_const 2).congr_deriv
  unfold lower
  field_simp
  ring

theorem monotone (ht : o.a ≤ t) (hu : t ≤ u) :
    upper o u ≤ upper o t ∧ lower o u ≤ lower o t := by
  constructor
  · apply decreases hu
    intro x hx
    have h := ht.trans hx.1
    exact ⟨_,(slopes h).1,div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (roots h).2.2.1.le))
        (sq_nonneg _)) (mul_pos two_pos (positive h)).le⟩
  apply decreases hu
  intro x hx
  have h := ht.trans hx.1
  exact ⟨_,(slopes h).2,div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (roots h).2.1.le))
      (sq_nonneg _)) (mul_pos two_pos (positive h)).le⟩

theorem variation (ht : o.a ≤ t) (hu : o.a ≤ u) :
    |upper o t-upper o u|+|lower o t-lower o u| = |o.h t-o.h u| := by
  have h := (roots ht).2.2.2.1
  have g := (roots hu).2.2.2.1
  rcases le_total t u with he|he
  · obtain ⟨hp,hq⟩ := monotone ht he
    rw [abs_of_nonneg (sub_nonneg.mpr hp),abs_of_nonneg (sub_nonneg.mpr hq),
      abs_of_nonneg (sub_nonneg.mpr (o.h_le ht he))]
    linarith only [h,g]
  obtain ⟨hp,hq⟩ := monotone hu he
  rw [abs_of_nonpos (sub_nonpos.mpr hp),abs_of_nonpos (sub_nonpos.mpr hq),
    abs_of_nonpos (sub_nonpos.mpr (o.h_le hu he))]
  linarith only [h,g]

end
end Tidal.Semicircle
