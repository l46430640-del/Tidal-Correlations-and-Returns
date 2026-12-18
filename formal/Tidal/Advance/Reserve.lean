import Tidal.Advance.Span
import Tidal.Science.Area

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Particle Tides Instant Spectral Watch

namespace Snapshot

/-- The reserve is computed from the reported absolute tolerance, before
the true area time or the accuracy of the report is known. -/
def budget (n : ℕ) (Y : ℝ) := 2*Y-log Y^(n+2)
def nats (n : ℕ) (N : Mat) := budget n (Cost.area N)
def phase (N : Mat) := Tube.phaseE ‖special N‖

theorem compare {T Y : ℝ} (ht : 4 ≤ T) (hy : |Y-T| ≤ T/2) :
    log T/2 ≤ log Y ∧ log Y ≤ 2*log T := by
  rw [abs_le] at hy
  have hp : 0 < Y := by linarith
  have hq : 0 < T := by linarith
  have hh (X : ℝ) : 2*log X = log (X^2) := by rw [log_pow]; norm_num
  rw [div_le_iff₀ two_pos,mul_comm (log Y),hh,hh]
  exact ⟨log_le_log hq (by nlinarith),log_le_log hp (by nlinarith)⟩

theorem reserve (n : ℕ) {K : ℝ} (hk : 0 < K) (L : ℝ) :
    ∀ᶠ T in atTop, ∀ Y, |Y-T| ≤ K*log T →
      budget n Y + L*log T^(n+1) ≤ 2*T ∧ 2*T ≤ budget n Y + (2^(n+2)+2*K)*log T^(n+2) := by
  filter_upwards [eventually_ge_atTop 4, Selection.log_dominated 1 (2*K),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop ((2:ℝ)^(n+2)*(2*K+L)))]
    with T ht he hl hh Y hy
  rw [pow_one] at he
  obtain ⟨ha,hb⟩ := compare ht (hy.trans (by linarith))
  have hp := zero_le_one.trans hl
  have h₁ := pow_le_pow_left₀ (half_pos (zero_lt_one.trans_le hl)).le ha (n+2)
  have h₂ := pow_le_pow_left₀ (le_trans (by positivity) ha) hb (n+2)
  have h₃ := mul_le_mul_of_nonneg_right hh (pow_nonneg hp (n+1))
  rw [div_pow,div_le_iff₀ (by positivity)] at h₁
  rw [mul_pow] at h₂
  rw [mul_comm (log T),← pow_succ] at h₃
  have h₄ : (2*K+L)*log T^(n+1) ≤ log Y^(n+2) := by
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(n+2) by positivity)
    rw [← mul_assoc,mul_comm _ (log Y ^ _)]
    exact h₃.trans h₁
  have ht' (k : ℕ) (h : 1 ≤ k) : 2*K*log T ≤ 2*K*log T^k := by
    have hx := pow_le_pow_right₀ hl h
    rw [pow_one] at hx
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  unfold budget
  constructor
  · linarith only [h₄,(abs_le.mp hy).2,ht' (n+1) (by omega)]
  linarith only [h₂,(abs_le.mp hy).1,ht' (n+2) (by omega)]

end Snapshot

end
end Tidal.Letter
