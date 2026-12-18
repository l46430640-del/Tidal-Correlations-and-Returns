import Tidal.Phase.Energy

open Set Filter Topology BianchiIX
namespace Tidal.Shadow
noncomputable section
open Turn Real

/-! Convert the gap-weighted one-turn bound to summable errors. -/

def budget (α t : ℝ) := exp (-(α*t))
def cost (d : ℝ) := 2 + log (1+4*d)

theorem dominates {α : ℝ} (ha : 0 < α) (k : ℕ) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C*t^k < exp (α*t) := by
  have hl := (tendsto_exp_div_pow_atTop k).comp
    (tendsto_id.const_mul_atTop ha : Tendsto (fun t : ℝ => α*t) atTop atTop)
  filter_upwards [hl.eventually (eventually_gt_atTop (C/α^k)),
    eventually_gt_atTop (0:ℝ)] with t h ht
  change C/α^k < exp (α*t)/(α*t)^k at h
  rw [mul_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at h
  exact lt_of_mul_lt_mul_right (by linarith only [h]) (show 0 ≤ α^k by positivity)

theorem budget_half {α t u : ℝ} (ha : 1 ≤ α) (h : t+1 ≤ u) :
    budget α u ≤ budget α t / 2 := by
  have h1 : 1 ≤ α*u-α*t := by nlinarith
  have hb : 2 ≤ exp (α*u-α*t) := by linarith [add_one_le_exp (α*u-α*t)]
  unfold budget
  rw [exp_neg,exp_neg,inv_eq_one_div,inv_eq_one_div,div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [exp_sub,le_div_iff₀ (by positivity)] at hb
  linarith

theorem amplitude_cost {v t d : ℝ} (ht : 1 ≤ t) (hv : 0 < v) (hv' : v ≤ 1)
    (he : d = (v/exp (-t))^2) :
    d = v^2*exp (2*t) ∧ 0 ≤ cost d ∧ cost d ≤ 8*t := by
  have h : d = v^2*exp (2*t) := by
    rw [he,exp_neg,div_inv_eq_mul,mul_pow,two_mul,exp_add,sq (exp t)]
  have dh : 0 ≤ d := he.ge.trans' (sq_nonneg _)
  refine ⟨h, add_nonneg (by norm_num) (log_nonneg (by linarith)),?_⟩
  have hl : 1+4*d ≤ 5*exp (2*t) := by
    rw [h]
    linarith [mul_le_mul_of_nonneg_right (show v^2 ≤ 1 by nlinarith) (exp_pos (2*t)).le,
      add_one_le_exp (2*t)]
  have hc := log_le_log (by positivity) hl
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hc
  unfold cost
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]

theorem budget_cost {α v t d z : ℝ} (ht : 1 ≤ t) (hv : 0 < v) (hv' : v ≤ 1)
    (he : d = (v/exp (-t))^2) (hs : 1 ≤ v*t^2)
    (hg : 1 ≤ (1-z)*t^3) (h : 336*t^8 < exp ((2-α)*t)) :
    42*cost d ≤ budget α t*d*(1-z) := by
  obtain ⟨h1,_,h2⟩ := amplitude_cost ht hv hv' he
  have hp : 0 < t := by linarith
  have hl : 1 ≤ (v*t^2)^2*((1-z)*t^3) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) hg
  have hr := mul_le_mul_of_nonneg_left hl (exp_pos ((2-α)*t)).le
  rw [sub_mul,sub_eq_add_neg,exp_add] at hr h
  rw [h1] at h2 ⊢
  rw [budget]
  apply le_of_mul_le_mul_right _ (show 0 < t^7 by positivity)
  linarith only [hr,h,mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ t^7)]

theorem weighted {H H' v w d b : ℝ}
    (hv : 0 < v) (hh : v < H) (hw : 0 < w) (hw' : w < H')
    (hd : 1 ≤ d) (hb : 0 < b) (ha : Result H H' v w d)
    (he : 42*cost d ≤ b*d*(1-phaseR H' w)) :
    |phaseR H' w - kasner (phaseR H v)| ≤ b/2 ∧
    12*(H'-H+(v+w)/2)/H ≤ b := by
  obtain ⟨hx,hx',_⟩ := phase_eq hw hw'
  have hy := (invert (show phaseR H v ∈ Ioo (0:ℝ) 1 from
    ⟨(phase_eq hv hh).1,(phase_eq hv hh).2.1⟩)).1.2
  have hp : 0 < d := by linarith
  have hk : 42*cost d ≤ b*d := he.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  obtain ⟨hl,hl',_,_,hs⟩ := ha
  change d * _ ≤ 21*cost d at hs
  change 2*d*_ ≤ cost d*v at hl'
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < d*(1-phaseR H' w) by
      exact mul_pos hp (sub_pos.mpr hx'))
    have hu : 1-phaseR H' w ≤ 1-phaseR H' w*kasner (phaseR H v) :=
      sub_le_sub_left (mul_le_of_le_one_right hx.le hy) _
    linarith only [hs, he, mul_le_mul_of_nonneg_left hu
      (mul_nonneg hp.le (abs_nonneg (phaseR H' w-kasner (phaseR H v))))]
  · rw [div_le_iff₀ (hv.trans hh)]
    apply le_of_mul_le_mul_left _ hp
    linarith only [hl',mul_le_mul_of_nonneg_right hk hv.le,
      mul_le_mul_of_nonneg_left hh.le (mul_pos hb hp).le, mul_pos (mul_pos hb hp) hv]

end
end Tidal.Shadow
