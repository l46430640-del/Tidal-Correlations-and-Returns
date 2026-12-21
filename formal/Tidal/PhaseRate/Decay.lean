import Tidal.Timing.Slices
import Mathlib.Analysis.Complex.ExponentialBounds

open Set Filter Topology Metric MeasureTheory
namespace Tidal.PhaseRate
noncomputable section
open scoped NNReal

open Shadow Real
variable {a : Train} {j : ℕ → ℕ} {C x t u : ℝ}

def K : ℝ := 336*8^2*512*3^9
def width (t : ℝ) := K*t^3*log t^15*exp (-(2*t))

theorem Kpos : 0 < K := by unfold K; positivity

theorem positive (ht : 1 < t) : 0 < width t := by
  have hl := log_pos ht
  have hp := zero_lt_one.trans ht
  have hk := Kpos
  unfold width
  positivity

theorem late (h : Timing.Chain a x j C) (i : ℕ) : 18 ≤ a.T i := by
  by_contra! hl
  have hu := (h.late.large 18 ((a.time_mono.monotone (Nat.zero_le i)).trans hl.le)).2.2.2.1
  have hd := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 9
  rw [← exp_nat_mul] at hd
  norm_num at hd hu
  linarith only [hd,hu]

theorem logarithm (ht : 1 < t) :
    log (width t) = log K + 3*log t + 15*log (log t) - 2*t := by
  have hl := log_pos ht
  have hp := zero_lt_one.trans ht
  have hk := Kpos
  rw [width,log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_mul hk.ne' (by positivity),log_pow,log_pow]
  norm_num [sub_eq_add_neg]

theorem decay (ht : 18 ≤ t) (hu : t ≤ u) :
    width u ≤ width t * exp (t-u) := by
  have ht' : 1 < t := by linarith
  have hu' := ht'.trans_le hu
  have hp := zero_lt_one.trans ht'
  have hq := zero_lt_one.trans hu'
  have hl : 1 ≤ log t := (le_log_iff_exp_le hp).mpr (exp_one_lt_three.le.trans (by linarith))
  have hm := log_le_log hp hu
  have hd : log (log u)-log (log t) ≤ log u-log t := by
    have h := log_le_sub_one_of_pos (div_pos (log_pos hu') (log_pos ht'))
    rw [log_div (log_pos hu').ne' (log_pos ht').ne'] at h
    refine h.trans (sub_le_iff_le_add.mpr ((div_le_iff₀ (log_pos ht')).mpr ?_))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hl)]
  have hr := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at hr
  rw [← log_le_log_iff (positive hu') (mul_pos (positive ht') (exp_pos _)),
    log_mul (positive ht').ne' (exp_pos _).ne',log_exp,logarithm ht',logarithm hu']
  linarith only [hd,hr,mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ht)]

theorem half (ht : 18 ≤ t) (hu : t+1 ≤ u) : width u ≤ width t/2 := by
  refine (decay ht (by linarith : t ≤ u)).trans ?_
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (positive (show 1 < t by linarith)).le
  rw [← neg_sub,exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hu,add_one_le_exp (u-t)])

theorem vanishes : Tendsto width atTop (𝓝 0) := by
  have hv : Tendsto (fun t : ℝ => t-18) atTop atTop :=
    tendsto_atTop.mpr fun v => (eventually_ge_atTop (v+18)).mono fun _ h => by linarith
  have hh := (tendsto_exp_neg_atTop_nhds_zero.comp hv).const_mul (width 18)
  simp only [mul_zero,Function.comp_def,neg_sub] at hh
  exact squeeze_zero' ((eventually_gt_atTop (1:ℝ)).mono fun _ h => (positive h).le)
    ((eventually_ge_atTop (18:ℝ)).mono fun _ h => decay le_rfl h) hh

end
end Tidal.PhaseRate
