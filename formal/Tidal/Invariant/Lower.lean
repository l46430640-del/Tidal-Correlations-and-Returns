import Tidal.Invariant.Pencil

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Invariant
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped ContDiff Classical
variable {o : Orbit} {n m p J W H E φ A B C F x y t θ : ℝ} {z : ℂ}

def factor (o : Orbit) (t : ℝ) := 32*(1+(o.amp t)⁻¹)*weight o t

theorem fraction (ht : o.a ≤ t) (θ : ℝ) :
    o.R t^2*cone (o.s t) θ^2 ≤ 4*(1+(o.amp t)⁻¹)*o.e t := by
  have he := Surge.positive ht
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cone_pos (o.s t) θ).le (cone_upper _ _) 2) (sq_nonneg (o.R t))
  refine h.trans ?_
  rw [mul_pow,cosh_sq,Orbit.amp,inv_div,show (4:ℝ)*(1+o.R t^2/o.e t)*o.e t =
    4*(o.e t+o.R t^2) by field_simp]
  unfold Orbit.e Orbit.j
  linarith only [sq_nonneg (o.p t)]

theorem lower (ht : o.a ≤ t) (θ : ℝ) :
    1 ≤ factor o t*o.R t^6*‖scalar o (t,θ)‖ := by
  have hh := polynomial ht (show ‖Circuit.wave o t θ‖ = 1 from Tides.phase_norm (pose_valid ht θ))
  rw [← magnitude ht] at hh
  have hw := weight_pos ht
  have hf := o.φpos ht
  have he := Surge.positive ht
  have ha : lapse o t θ ^ 4 = o.R t^8*o.φ t^2*cone (o.s t) θ^2 := by
    simp only [lapse,show (4:ℕ) = 2*2 from rfl,pow_mul,mul_pow,sq_sqrt hf.le,root_sq]
    ring
  rw [ha] at hh
  apply le_of_mul_le_mul_left _ (show 0 < o.φ t^2*o.e t by positivity)
  unfold factor
  linarith only [hh,mul_le_mul_of_nonneg_left (fraction ht θ)
    (show 0 ≤ 8*weight o t*o.R t^6*o.φ t^2*‖scalar o (t,θ)‖ by positivity)]

theorem factor_le (ht : o.a ≤ t) (h : 3 ≤ o.amp t) : factor o t ≤ 64*o.h t^2 := by
  have ha : (o.amp t)⁻¹ ≤ 1/3 := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) h
  have hw := weight_pos ht
  unfold factor
  linarith only [mul_le_mul_of_nonneg_right ha hw.le,weight_le ht]

theorem late (o : Orbit) :
    ∀ᶠ t in atTop, ∀ θ : ℝ, 1 ≤ 64*o.h t^2*o.R t^6*‖scalar o (t,θ)‖ := by
  filter_upwards [eventually_ge_atTop o.a,
    o.amplitude.eventually (eventually_ge_atTop 3)] with t ht h θ
  exact (lower ht θ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (factor_le ht h) (by positivity)) (norm_nonneg _))

end
end Tidal.Invariant
