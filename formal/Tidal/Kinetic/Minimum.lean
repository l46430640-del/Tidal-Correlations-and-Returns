import Tidal.Kinetic.Sharp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

def drop (q t : ℝ) := sin t*cos t/2+(1/2-q^2)*t

theorem ddrop (q t : ℝ) : HasDerivAt (drop q) (cos t^2-q^2) t := by
  apply ((((hasDerivAt_sin t).mul (hasDerivAt_cos t)).div_const 2).add
    ((hasDerivAt_id' t).const_mul (1/2-q^2))).congr_deriv
  linarith only [sin_sq_add_cos_sq t]

theorem Critical.half (h : Critical q) (ht : t ∈ Icc (0:ℝ) π) : 0 ≤ drop q t := by
  have ht' : 0 ≤ last q := h.interval.1.le
  have he : cos (last q) = -q := cos_arccos h.neg.1.le h.neg.2.le
  have hz : drop q (last q) = 0 := h.oscillation
  rcases le_or_gt t (π/2) with ha|ha
  · have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1,pi_pos]) ha
    exact add_nonneg (by positivity) (mul_nonneg (by linarith only [h.gap]) ht.1)
  rcases le_or_gt t (last q) with hb|hb
  · apply hz.symm.trans_le
    apply decreases hb
    intro r hr
    have hu := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ r from ht.1.trans hr.1)
      (arccos_le_pi _) hr.2
    have hl := cos_le_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ π/2 by positivity)
      (hr.2.trans (show last q ≤ π from arccos_le_pi _)) (ha.le.trans hr.1)
    rw [show arccos (-q) = last q from rfl,he] at hu
    rw [cos_pi_div_two] at hl
    exact ⟨_,ddrop ..,by nlinarith only [hu,hl,h.pos]⟩
  · apply hz.symm.trans_le
    apply increasing (b := t) _ (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb.le
    intro r hr
    have hh := cos_le_cos_of_nonneg_of_le_pi ht' (hr.2.trans ht.2) hr.1
    rw [he] at hh
    exact ⟨_,ddrop ..,by nlinarith only [hh,h.pos]⟩

theorem Critical.fraction (h : Critical q) (ht : 0 ≤ t) : 0 ≤ drop q t := by
  rcases le_or_gt t π with hp|hp
  · exact h.half ⟨ht,hp⟩
  obtain ⟨j,hj,_⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos t 0
  rw [zero_add,zsmul_eq_mul] at hj
  let u := t-(j:ℝ)*π
  have hs : sin u*cos u = sin t*cos t := by
    have he : sin (2*u) = sin (2*t) := by
      rw [show 2*u = 2*t-(j:ℝ)*(2*π) by unfold u; ring,sin_sub_int_mul_two_pi]
    rw [sin_two_mul,sin_two_mul] at he
    linarith only [he]
  have hl : u < t := hj.2.trans hp
  have hd : 0 ≤ drop q u := h.half (Ico_subset_Icc_self hj)
  rw [drop,hs] at hd
  unfold drop
  linarith only [hd,mul_pos h.gap (sub_pos.mpr hl)]

theorem Critical.minimum (h : Critical q) :
    IsLeast (Set.range fun t : Set.Ioi (0:ℝ) =>
      (∫ x in (0:ℝ)..(t:ℝ), cos x^2)/(t:ℝ)) (q^2) := by
  constructor
  · refine ⟨⟨last q,h.interval.1⟩,?_⟩
    simp only [integral_cos_sq,sin_zero,mul_zero,sub_zero]
    rw [div_eq_iff h.interval.1.ne']
    linarith only [h.oscillation]
  · rintro _ ⟨⟨t,ht⟩,rfl⟩
    simp only [integral_cos_sq,sin_zero,mul_zero,sub_zero]
    rw [le_div_iff₀ ht]
    have hd := h.fraction (le_of_lt ht)
    unfold drop at hd
    linarith only [hd]

/-- The sharp coefficient in both radial inequalities is exactly
the lowest kinetic fraction of a harmonic oscillator from a zero. -/
theorem sharp :
    ∃ β ∈ Ioo (3/8:ℝ) (1/2),
      IsLeast (Set.range fun t : Set.Ioi (0:ℝ) =>
        (∫ x in (0:ℝ)..(t:ℝ), cos x^2)/(t:ℝ)) β ∧
      IsGreatest {c | shares c} β ∧ IsGreatest {c | gains c} β := by
  obtain ⟨q,h,hq⟩ := critical
  exact ⟨q^2,⟨hq,by linarith only [h.gap]⟩,h.minimum,h.sharp⟩

end
end Tidal.Kinetic
