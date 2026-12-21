import Tidal.Slices.Symmetry
import Tidal.Slices.Comparison

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Slices
noncomputable section
open scoped NNReal

open Real Flux Selection Ribbon
open Turn (State Orbit)
open Generic (Recurs Station Survey Standard)
open scoped ENNReal
variable {T S C D s t r σ l : ℝ} {x y : State} {u : Base} {v : Screen}


theorem sufficient {v : ℝ} (h : Flux.lower (T+20) ≤ exp (-20)*v)
    (ht : 20 ≤ T) (hs : s ∈ Icc (0:ℝ) 2) : Flux.lower (T+s) ≤ exp (-s)*v := by
  refine (reserve ht hs).trans ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_)
  rw [← mul_assoc,← exp_add,show 20-s+ -20 = -s by ring]

theorem between (ht : 20 ≤ x 0) (hl : 4 ≤ log (x 0)) (hc : 1 ≤ C)
    (h : Rough C x) (k : Rough D (shift 20 x)) (hs : s ∈ Icc (0:ℝ) 2) :
    Rough (2*C) (shift s x) := by
  have hp := zero_lt_one.trans h.time
  have hh : 0 < log (x 0) := log_pos h.time
  have he : x 0 ≤ x 0+s := le_add_of_nonneg_right hs.1
  have hv := hp.trans_le he
  have hm := log_le_log hp he
  have hd := k.density
  rw [lapse] at hd
  refine ⟨h.time.trans_le he,by rw [lapse]; exact sufficient hd ht hs,?_,?_,?_⟩
  · rw [energy]
    refine (mul_le_of_le_one_left (State.hpos x).le (exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))).trans
      (h.energy.trans ?_)
    change 4*C/x 0 ≤ 4*(2*C)/(x 0+s)
    rw [div_le_div_iff₀ hp hv]
    linarith only [mul_le_mul_of_nonneg_right
      (show x 0+s ≤ 2*x 0 by linarith [hs.2]) (by linarith : 0 ≤ C)]
  · have ha : 4 ≤ 8*C*x 0*log (x 0)^3 := by
      linarith only [mul_le_mul (show 20 ≤ 8*C*x 0 by nlinarith)
        (one_le_pow₀ (show 1 ≤ log (x 0) by linarith) (n := 3)) (by norm_num) (by nlinarith)]
    refine (abs_sub (x 4) (2*s)).trans ?_
    rw [abs_of_nonneg (by linarith [hs.1] : 0 ≤ 2*s)]
    change _ ≤ 8*(2*C)*(x 0+s)*log (x 0+s)^3
    linarith only [h.twist,ha,hs.2,mul_le_mul_of_nonneg_left
      (mul_le_mul he (pow_le_pow_left₀ hh.le hm 3) (by positivity) hv.le) (by linarith : 0 ≤ C)]
  intro hz
  obtain ⟨_,ha,hb,hc',_⟩ := h.crossing hz
  obtain ⟨ha',_,_,_,hf⟩ := k.crossing hz
  have hi : clearance (x 0+s) ≤ clearance (x 0) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  rw [speed_eq] at ha'
  constructor
  · rw [speed_eq]; exact sufficient ha' ht hs
  · rw [invariant]; exact hi.trans ha
  · rw [invariant]; exact hi.trans hb
  · rw [invariant]; exact hi.trans hc'
  have hf' : tanh ((x 0+20)/(2*log (x 0+20)^2))*gap x ≤ |State.h x-2*State.n x| := by
    apply le_of_mul_le_mul_left _ (exp_pos (-20))
    rw [gap_eq,energy,lapse,mul_left_comm (2:ℝ),← mul_sub,abs_mul,
      abs_of_pos (exp_pos _),mul_left_comm (tanh _)] at hf
    exact hf
  rw [gap_eq,energy,lapse,mul_left_comm (2:ℝ),← mul_sub,abs_mul,
    abs_of_pos (exp_pos _),mul_left_comm (tanh _)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (contrast_time hv (hl.trans hm) (by linarith [hs.2]) (by linarith [hs.1]))
    (sqrt_nonneg _)).trans hf') (exp_pos _).le

end
end Tidal.Slices
