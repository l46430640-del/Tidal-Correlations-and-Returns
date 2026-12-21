import Tidal.Soliton.Shape

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Soliton
noncomputable section
open scoped NNReal

open Complex
variable {z : ℂ}

namespace Thin
variable (h : Thin z)
include h

theorem roof_left : ‖roof z - -z‖ ≤ Real.exp (2*z.re) := by
  simpa only [roof_even,neg_re,neg_mul_neg] using h.neg.roof_right

theorem tilt_left : ‖tilt z - -1‖ ≤ 2 * Real.exp (2*z.re) := by
  simpa only [tilt_odd,neg_re,neg_mul_neg,← neg_add,norm_neg,sub_eq_add_neg,neg_neg]
    using h.neg.tilt_right

theorem roof_bound : ‖roof z‖ ≤ ‖z‖ + 1 := by
  rcases le_total 0 z.re with hz | hz
  · have hr := h.roof_right.trans (Real.exp_le_one_iff.mpr (by linarith))
    exact (norm_le_norm_sub_add (roof z) z).trans (by linarith)
  · have hr := h.roof_left.trans (Real.exp_le_one_iff.mpr (by linarith))
    have hm := norm_le_norm_sub_add (roof z) (-z)
    rw [norm_neg] at hm
    linarith

theorem roof_lower : |z.re| ≤ (roof z).re := by
  rw [roof,log_re,abs_le]
  exact ⟨neg_le.mp ((Real.log_exp (-z.re)).symm.le.trans
    (Real.log_le_log (Real.exp_pos _) h.backward)),
    (Real.log_exp z.re).symm.le.trans (Real.log_le_log (Real.exp_pos _) h.bound)⟩

theorem roof_upper : (roof z).re ≤ |z.re| + 1 := by
  rcases le_total 0 z.re with hz | hz
  · rw [abs_of_nonneg hz]
    have hr := (Complex.re_le_norm _).trans
      (h.roof_right.trans (Real.exp_le_one_iff.mpr (by linarith)))
    rw [sub_re] at hr
    linarith
  · rw [abs_of_nonpos hz]
    have hr := (Complex.re_le_norm _).trans
      (h.roof_left.trans (Real.exp_le_one_iff.mpr (by linarith)))
    rw [sub_re,neg_re] at hr
    linarith

theorem roof_exp : exp (-2*roof z) = 1 / den z ^ 2 := by
  rw [neg_mul,exp_neg,show (2:ℂ)*roof z = roof z + roof z by ring,exp_add,
    roof,exp_log h.ne,pow_two,one_div]

theorem identity : 1 - tilt z ^ 2 = 4 * exp (-2*roof z) := by
  rw [h.roof_exp,tilt,div_pow]
  have hn := h.ne
  field_simp
  have he : exp z * exp (-z) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  unfold den
  linear_combination 4 * he

theorem roof_rate {u : ℝ → ℂ} {t : ℝ} {S : Set ℝ} {v : ℂ}
    (hu : HasDerivWithinAt u v S t) (hz : u t = z) :
    HasDerivWithinAt (fun s => roof (u s)) (v * tilt z) S t := by
  subst z
  have ht := (hu.cexp.add hu.neg.cexp).clog_real h.slit
  convert ht using 1 <;> try rfl
  simp only [tilt,den,Pi.neg_apply,Pi.add_apply]
  ring

theorem tilt_rate {u : ℝ → ℂ} {t : ℝ} {S : Set ℝ} {v : ℂ}
    (hu : HasDerivWithinAt u v S t) (hz : u t = z) :
    HasDerivWithinAt (fun s => tilt (u s)) (v * (1 - tilt z ^ 2)) S t := by
  subst z
  have ht := (hu.cexp.sub hu.neg.cexp).div (hu.cexp.add hu.neg.cexp) h.ne
  convert ht using 1 <;> try rfl
  have hn := h.ne
  unfold den at hn
  simp only [tilt,den,Pi.neg_apply,Pi.add_apply,Pi.sub_apply]
  field_simp
  ring

end Thin

end
end Tidal.Soliton
