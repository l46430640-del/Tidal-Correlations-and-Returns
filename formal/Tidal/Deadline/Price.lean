import Tidal.Deadline.Protect
import Tidal.Cluster.Window

open Set Filter Topology Real MeasureTheory
namespace Tidal.Deadline
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Budget (tilt tilt_bounds)

variable {p c b M m L : ℝ} {a W : ℕ} {S : Set ℝ}

private theorem inflate {t z : ℝ} (ht : 4 ≤ t) (hz : 0 ≤ z) :
    (2*t+z*log t)/2 ≤ tilt t * (2*t+z*log t) + (1+z/2) := by
  have hp : 0 < t := by linarith
  have h : (1/t)*(2*t+z*log t) ≤ 2+z := by
    rw [one_div,inv_mul_le_iff₀ hp]
    linarith only [hz,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hz]
  unfold tilt
  linarith only [h]

private theorem invoice (hp : 2 < p) (hL : 0 ≤ L) (ht : 4 ≤ level a)
    (hM : 2*level a+(p+2*W)*log (level a)+
      4*(1+(p+2*W)/2+W*log 48+L)+5 ≤ M) :
    premium p a + (W*rate a + L) ≤ tilt (level a)*(M-5) := by
  have hw : (0:ℝ) ≤ W := by positivity
  have h₁ : 0 ≤ p+2*W := by linarith
  have h₂ := log_nonneg (by norm_num : (1:ℝ) ≤ 48)
  have hs := (tilt_bounds ht).1
  have h₃ := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ tilt (level a))
  have h₄ := mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ 4*(1+(p+2*W)/2+W*log 48+L))
  unfold premium rate
  rw [log_mul (by norm_num) (by linarith : level a ≠ 0)]
  linarith only [h₃,h₄,inflate ht h₁]

theorem table (hp : 2 < p) (hc : p+2*W < c) (hL : 0 ≤ L) (b : ℝ) :
    ∀ᶠ m in atTop, let M := 2*log m+c*log (log m)+b
    M ≤ 2*m ∧ ∀ a, 4 ≤ level a → size a ≤ 6*m →
        premium p a + (W*rate a + L) ≤ tilt (level a)*(M-5) := by
  let z := p+2*W
  have hz : 0 ≤ z := by unfold z; positivity
  let K := 4*(1+z/2+W*log 48+L)+5
  have hd : 0 < c-z := sub_pos.mpr hc
  have hw : 0 < c := by linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    tendsto_log_atTop.eventually (eventually_ge_atTop b),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually
      (eventually_ge_atTop ((6+z+K-b)/(c-z))),
    Selection.log_dominated 1 (3+c)] with m hm h₁ h₂ h₃ h₄
  have hu : 0 < log m := by linarith
  have hv := zero_lt_one.trans_le hm
  rw [pow_one] at h₄
  refine ⟨?_,fun a ha h => ?_⟩
  · linarith only [h₂,h₄,mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos hu) hw.le,hw,hv]
  apply invoice hp hL ha
  have hh : Resolution.count a ≤ 8*m := by
    unfold Resolution.count
    unfold size at h
    push_cast
    linarith
  have ht : level a ≤ log m+3 := by
    have h := log_le_log (zero_lt_one.trans (Resolution.count_gt a)) hh
    rw [log_mul (by norm_num) hv.ne',show (8:ℝ) = 2^3 by norm_num,log_pow] at h
    norm_num at h
    unfold level
    linarith only [h,log_two_lt_d9]
  have hl : log (level a) ≤ 1+log (log m) := by
    have h := log_le_log (by linarith : 0 < level a)
      (ht.trans (show log m+3 ≤ 2*log m by linarith))
    rw [log_mul two_ne_zero hu.ne'] at h
    linarith only [h,log_two_lt_d9]
  change _ ≤ log (log m) at h₃
  have he := (div_le_iff₀ hd).mp h₃
  rw [add_assoc _ (4*_) 5]
  change 2*level a+z*log (level a)+K ≤ 2*log m+c*log (log m)+b
  linarith only [ht,he,mul_le_mul_of_nonneg_left hl hz]

end
end Tidal.Deadline
