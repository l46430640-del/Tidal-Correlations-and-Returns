import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Soliton
noncomputable section
open scoped NNReal

open Complex
variable {z : ℂ}

/-- The unnormalised hyperbolic cosine gives zero intercepts for the
two asymptotes of the logarithm. -/
def den (z : ℂ) := exp z + exp (-z)
def roof (z : ℂ) := log (den z)
def tilt (z : ℂ) := (exp z - exp (-z)) / den z

def Thin (z : ℂ) := |z.im| ≤ 1/2

theorem Thin.neg (h : Thin z) : Thin (-z) := by simpa [Thin] using h

theorem den_even (z : ℂ) : den (-z) = den z := by simp [den,add_comm]

theorem roof_even (z : ℂ) : roof (-z) = roof z := by rw [roof,den_even]; rfl

theorem tilt_odd (z : ℂ) : tilt (-z) = -tilt z := by
  rw [tilt,den_even,neg_neg,← neg_sub,neg_div]
  rfl

def path (z : ℂ) (t : ℝ) := exp z + t * exp (-z)

namespace Thin
variable (h : Thin z)
include h

theorem re_pos : 0 < (exp z).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_le_one (h.trans (by norm_num)))

theorem positive {t : ℝ} (ht : 0 ≤ t) : 0 < (path z t).re := by
  simp only [path,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact add_pos_of_pos_of_nonneg h.re_pos (mul_nonneg ht h.neg.re_pos.le)

theorem den_pos : 0 < (den z).re := add_pos h.re_pos h.neg.re_pos

theorem ne : den z ≠ 0 := fun e => by have := h.den_pos; rw [e,zero_re] at this; exact lt_irrefl _ this

theorem slit : den z ∈ slitPlane := mem_slitPlane_iff.mpr (.inl h.den_pos)

theorem lower {t : ℝ} (ht : 0 ≤ t) : Real.exp z.re ≤ ‖path z t‖ := by
  have hp : 0 < (exp (-2*z)).re := by
    rw [Complex.exp_re]
    apply mul_pos (Real.exp_pos _) (Real.cos_pos_of_le_one ?_)
    simp only [mul_im,neg_re,neg_im,Complex.re_ofNat,Complex.im_ofNat,neg_zero,
      zero_mul,add_zero,abs_mul,abs_neg]
    unfold Thin at h
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hl : 1 ≤ ‖1 + (t:ℂ)*exp (-2*z)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [add_re,one_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg ht hp.le)
  have he : path z t = exp z * (1 + (t:ℂ)*exp (-2*z)) := by
    rw [path,mul_add,mul_one,mul_left_comm,← exp_add,show z + -2*z = -z by ring]
  rw [he,norm_mul,norm_exp]
  exact le_mul_of_one_le_right (Real.exp_pos _).le hl

theorem bound : Real.exp z.re ≤ ‖den z‖ := by
  simpa only [path,ofReal_one,one_mul,den] using h.lower zero_le_one

theorem backward : Real.exp (-z.re) ≤ ‖den z‖ := by
  simpa only [den_even,neg_re] using h.neg.bound

theorem tilt_bound : ‖tilt z‖ ≤ 2 := by
  rw [tilt,norm_div,div_le_iff₀ (norm_pos_iff.mpr h.ne)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_exp,norm_exp,neg_re,two_mul]
  exact add_le_add h.bound h.backward

theorem fraction {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (-z) / path z t‖ ≤ Real.exp (-2*z.re) := by
  rw [norm_div,norm_exp,neg_re]
  have hb : 0 < Real.exp z.re := Real.exp_pos _
  rw [div_le_iff₀ (hb.trans_le (h.lower ht))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.lower ht) (Real.exp_pos _).le)
  rw [← Real.exp_add,show -2*z.re + z.re = -z.re by ring]

theorem tilt_right : ‖tilt z - 1‖ ≤ 2 * Real.exp (-2*z.re) := by
  have he : tilt z - 1 = -(2:ℂ) * (exp (-z) / den z) := by
    unfold tilt
    have hn := h.ne
    field_simp
    unfold den
    ring
  rw [he,norm_mul,norm_neg,Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [path,ofReal_one,one_mul,den] using h.fraction zero_le_one

theorem roof_right : ‖roof z - z‖ ≤ Real.exp (-2*z.re) := by
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun r => log (path z r)) (exp (-z) / path z t) (Icc 0 1) t := by
    have hr : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 t := by
      simpa only [ofReal_one] using (hasDerivAt_id' t).ofReal_comp
    have hp : HasDerivAt (path z) (exp (-z)) t := by
      unfold path
      simpa only [one_mul] using (hr.mul_const (exp (-z))).const_add (exp z)
    exact hp.hasDerivWithinAt.clog_real (mem_slitPlane_iff.mpr (.inl (h.positive ht.1)))
  have hb := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ ht => h.fraction ht.1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have he := log_exp (x := z) (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])
  simpa only [path,ofReal_one,one_mul,ofReal_zero,zero_mul,add_zero,he,sub_zero,
    norm_one,mul_one,roof,den] using hb

end Thin

end
end Tidal.Soliton
