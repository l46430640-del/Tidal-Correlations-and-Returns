import Tidal.Budget.Cover

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open Resolution (log_count count_gt)

/-- A budget for W arbitrary digits before the last run of twos.
The marginal logarithmic cost is two, uniformly in W. -/
def reading (m W : ℝ) := 2*log m+2*W*log (log m/W)+15*log (log m)+32*W

def tune (m W : ℝ) := ⌈log m/W⌉₊

variable {m W H u : ℝ} {a : ℕ}

private theorem charge_bound (hm : 0 < m) (hl : 4 ≤ log m)
    (ha : Resolution.count a ≤ 8*m) (hu : u ≤ W) (hw : 0 ≤ W) (j : ℕ) :
    let t := Resolution.count j
    tariff a j+log (48*t)*(u+3) ≤
      log m+2*log (log m)+5*log t+20+(log t+5)*W := by
  intro t
  have hM := lt_of_lt_of_le (by norm_num : (0:ℝ)<4) hl
  have h₁ : log (Resolution.count a) ≤ log m+3 := by
    have h := log_le_log (zero_lt_one.trans (count_gt a)) ha
    rw [log_mul (by norm_num) hm.ne',show (8:ℝ) = 2^3 by norm_num,log_pow] at h
    norm_num at h
    linarith only [h,log_two_lt_d9]
  have h₂ : log (log (Resolution.count a)) ≤ 1+log (log m) := by
    have h := log_le_log (zero_lt_one.trans (log_count a))
      (h₁.trans (show log m+3 ≤ 2*log m by linarith))
    rw [log_mul two_ne_zero hM.ne'] at h
    linarith only [h,log_two_lt_d9]
  have ht : 4 ≤ t := scale j
  have h₃ := log_pos (show 1 < 48*t by linarith)
  have h₄ : log (48*t) ≤ log t+5 := by
    have hv := log_le_log (by norm_num : (0:ℝ)<48) (by norm_num : (48:ℝ) ≤ 2^6)
    rw [log_mul (by norm_num) (by linarith : t ≠ 0)]
    rw [log_pow,Nat.cast_ofNat] at hv
    linarith only [hv,log_two_lt_d9]
  have h₅ := mul_le_mul_of_nonneg_left hu h₃.le
  unfold tariff
  linarith only [h₁,h₂,h₄,h₅,mul_le_mul_of_nonneg_right h₄ hw]

private theorem tuned (hw : W ∈ Icc 1 (log m)) :
    let t := Resolution.count (tune m W)
    log m ≤ W*(t-1) ∧ log t ≤ log (log m/W)+3 ∧ log t ≤ log (log m)+3 := by
  intro t
  have hp := zero_lt_one.trans_le hw.1
  have ht : 4 ≤ t := scale _
  have hs : 1 ≤ log m/W := (one_le_div hp).mpr hw.2
  have hu : log m/W+4 ≤ t ∧ t < log m/W+5 := by
    unfold t Resolution.count tune
    push_cast
    constructor
    · linarith only [Nat.le_ceil (log m/W)]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ log m/W by linarith only [hs])]
  have h := log_le_log (show 0 < t by linarith)
    (show t ≤ 8*(log m/W) by linarith only [hu.2,hs])
  rw [log_mul (by norm_num) (by linarith : log m/W ≠ 0),show (8:ℝ) = 2^3 by norm_num,
    log_pow,Nat.cast_ofNat] at h
  have h₂ : log t ≤ log (log m/W)+3 := by linarith only [h,log_two_lt_d9]
  refine ⟨(div_le_iff₀' hp).mp (by linarith only [hu.1]),h₂,?_⟩
  linarith only [h₂, (log_le_log (zero_lt_one.trans_le hs)
    (div_le_self (hp.le.trans hw.2) hw.1))]

theorem pays (hw : W ∈ Icc 1 (log m)) (hm : 0 < m) (hl : 4 ≤ log m)
    (ha : Resolution.count a ≤ 8*m) (hc : H+log 4+100 ≤ log (log m)) (hu : u ≤ W) :
    let j := tune m W
    let t := Resolution.count j
    (tariff a j+log (48*t)*(u+3))/tilt t+1 < reading m W-H-log 4 := by
  intro j t
  let P := tariff a j+log (48*t)*(u+3)
  have h := charge_bound hm hl ha hu (zero_le_one.trans hw.1) j
  have ht : 4 ≤ t := scale j
  have ht' : 0 < t := by linarith
  have hv := zero_lt_one.trans_le hw.1
  have h₁ := log_le_sub_one_of_pos ht'
  have h₂ := log_le_sub_one_of_pos (hv.trans_le hw.2)
  obtain ⟨hr,h₃,h₄⟩ := tuned hw
  have hd : 0 < t-1 := by linarith
  have he : P/(t-1) ≤ 6*W+12 := by
    rw [div_le_iff₀ hd]
    linarith only [h,hr,h₁,h₂,ht,hv,mul_le_mul_of_nonneg_right h₁ hv.le,
      mul_le_mul_of_nonneg_right ht hv.le]
  have he' : P/tilt t = 2*P+2*(P/(t-1)) := by
    unfold tilt
    rw [show (1:ℝ)-1/t = (t-1)/t by field_simp]
    field_simp
    ring
  change P/tilt t+1 < _
  unfold reading
  linarith only [h,he,he',h₄,hc,hw.1,mul_le_mul_of_nonneg_right h₃ hv.le]

end
end Tidal.Budget
