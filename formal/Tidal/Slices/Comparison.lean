import Tidal.Ribbon.Tube

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Slices
noncomputable section
open scoped NNReal

open Real Flux Selection Ribbon
open Turn (State Orbit)
open Generic (Recurs Station Survey Standard)
open scoped ENNReal
variable {T S C D s t r σ l : ℝ} {x y : State} {u : Base} {v : Screen}


/-! The endpoints of a bounded interval of scale factors suffice to
control the lower bounds and the two distinct crossing exclusions. -/

theorem contrast_time (hp : 0 < T) (hl : 4 ≤ log T) (he : T ≤ S) (hu : S ≤ 2*T) :
    tanh (T/(2*log T^2)) ≤ tanh (S/(2*log S^2)) := by
  have h := hp.trans_le he
  have hm := log_le_log hp he
  have ha := log_le_sub_one_of_pos (div_pos h hp)
  rw [log_div h.ne' hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at ha
  have hk : log S ≤ log T+1 := by nlinarith
  have hj : log S+log T ≤ log T^2 := by nlinarith
  have ht : 0 < log T := by linarith
  have hs := ht.trans_le hm
  have hv : T/(2*log T^2) ≤ S/(2*log S^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul (show (log S-log T)*T ≤ S-T by linarith only [ha]) hj
      (by linarith) (sub_nonneg.mpr he)]
  rw [tanh_eq,tanh_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul (exp_le_exp.mpr hv) (exp_le_exp.mpr (neg_le_neg hv))
    (exp_pos _).le (exp_pos _).le]

theorem reserve (ht : 20 ≤ T) (hs : s ∈ Icc (0:ℝ) 2) :
    Flux.lower (T+s) ≤ exp (20-s)*Flux.lower (T+20) := by
  have hp : 1 < T+s := by linarith [hs.1]
  have hh := log_pos hp
  have hv : 0 < T+s := zero_lt_one.trans hp
  have hq : 0 < T+20 := by linarith
  have hq' : 0 < log (T+20) := log_pos (by linarith)
  have hn : log (T+20) ≤ 2*log (T+s) := by
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log hq
      (show T+20 ≤ (T+s)^2 by nlinarith [hs.1])
  have he : 16 ≤ exp (20-s) := by linarith [add_one_le_exp (20-s),hs.2]
  unfold Flux.lower
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity))
  linarith only [mul_le_mul (show T+20 ≤ 2*(T+s) by linarith [hs.1])
    (pow_le_pow_left₀ hq'.le hn 3) (by positivity) (by positivity)]

end
end Tidal.Slices
