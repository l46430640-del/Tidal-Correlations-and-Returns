import Tidal.PhaseRate.Decay

open Set Filter Topology Metric MeasureTheory
namespace Tidal.PhaseRate
noncomputable section
open scoped NNReal

open Shadow Real
variable {a : Train} {j : ℕ → ℕ} {C x t u : ℝ}

theorem evaluate {v d z : ℝ} (ht : 1 < t) (hv : 0 < v) (hv' : v ≤ 1)
    (he : d = (v/exp (-t))^2)
    (hs : 1 ≤ v*(8*t*log t^3)) (hg : 1 ≤ (1-z)*(512*(3*log t)^9)) :
    42*cost d ≤ width t*d*(1-z) := by
  obtain ⟨hd,_,hc⟩ := amplitude_cost ht.le hv hv' he
  have hp := zero_lt_one.trans ht
  have h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hs) hg
  calc
    _ ≤ 336*t := by linarith only [hc]
    _ ≤ 336*t * ((v*(8*t*log t^3))^2*((1-z)*(512*(3*log t)^9))) :=
      le_mul_of_one_le_right (by positivity) h
    _ = width t*d*(1-z) := by
      rw [width,hd,exp_neg,K]
      field_simp

variable (h : Timing.Chain a x j C)
include h

theorem tall (i : ℕ) : 1 ≤ a.d i :=
  (a.tall (zero_lt_one.trans (h.time_gt i)).le (h.late.speed i) (h.late.sizes i).2.2.1).1

theorem speed (i : ℕ) : 1 ≤ a.v i*(8*a.T i*log (a.T i)^3) := by
  have hs := ((h.slice i).crossing (a.chain i).left).velocity
  have ht := zero_lt_one.trans (h.time_gt i)
  have hl := log_pos (h.time_gt i)
  exact (div_le_iff₀ (by positivity : 0 < 8*a.T i*log (a.T i)^3)).mp hs

theorem gap (i : ℕ) :
    1 ≤ (1-a.r (i+1))*(512*(3*log (a.T i))^9) := by
  have hs := ((h.slice (i+1)).crossing (a.chain (i+1)).left).left
  rw [Selection.read_chart,abs_of_neg (sub_neg.mpr (a.observed (i+1)).2),neg_sub] at hs
  have hp := zero_lt_one.trans (h.time_gt (i+1))
  have hl := log_pos (h.time_gt (i+1))
  obtain ⟨ht,hc,_⟩ := h.late.sizes i
  have hh := log_le_log hp (h.late.time_upper i ht hc (tall h i))
  rw [log_pow] at hh
  push_cast at hh
  refine ((div_le_iff₀ (by positivity : 0 < 512*log (a.T (i+1))^9)).mp hs).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl.le hh 9) (by norm_num)) (sub_nonneg.mpr (a.observed _).2.le)

theorem weights (i : ℕ) :
    |defect a.r i| ≤ width (a.T i)/2 ∧
    12*(a.H (i+1)-a.H i+(a.v i+a.v (i+1))/2)/a.H i ≤ width (a.T i) :=
  weighted (a.vpos i) (a.vlt i) (a.vpos (i+1)) (a.vlt (i+1)) (tall h i)
    (positive (h.time_gt i)) (h.late.bound i)
    (evaluate (h.time_gt i) (a.vpos i) ((a.vlt i).le.trans (h.late.h_le i))
      (a.d_eq _) (speed h i) (gap h i))

end
end Tidal.PhaseRate
