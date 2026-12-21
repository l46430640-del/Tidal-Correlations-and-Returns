import Tidal.Tally.Block

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tally
noncomputable section
open scoped NNReal

open Real Timing Shadow
open scoped Classical
variable {C x K M t θ z : ℝ} {J : ℕ → ℕ} {i k : ℕ}

open BianchiIX Entropy Crossover Watch
variable {S : Set ℝ} {ε D y : ℝ} {n : ℕ}

theorem relative (he : 0 < ε) (n i : ℕ) :
    log (size n) ≤ log (size i)+(ε+|log ε|)+ε*|(n:ℝ)-i| := by
  have hp := size_pos i
  have hv := size_pos n
  have h₁ : size n / size i ≤ 1 + |(n:ℝ)-i| := by
    rw [div_le_iff₀ hp,add_mul,one_mul]
    have hl := le_mul_of_one_le_right (abs_nonneg ((n:ℝ)-i)) (one_le_two.trans (size_le i))
    unfold size at *
    linarith only [hl,le_abs_self ((n:ℝ)-i)]
  have h₂ := log_le_sub_one_of_pos (mul_pos he (div_pos hv hp))
  rw [log_mul he.ne' (div_pos hv hp).ne',log_div hv.ne' hp.ne'] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ he.le,neg_le_abs (log ε)]

theorem shift (he : 0 < ε) (hk : 0 ≤ K) :
    ∃ D ≥ 0, ∀ i n : ℕ,
      K*log (size n) ≤ ε*|(n:ℝ)-i|+D*log (size i) := by
  let ρ := ε/(K+1)
  have hp : 0 < ρ := by unfold ρ; positivity
  have hv := log_two_pos
  let c := K*(ρ+|log ρ|)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨K+c/log 2,by positivity,fun i n => ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (relative hp n i) hk
  have h₂ : K*ρ ≤ ε := by
    calc
      _ ≤ (K+1)*ρ := by gcongr; linarith
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (two i) (show 0 ≤ c/log 2 by positivity)
  rw [div_mul_cancel₀ _ hv.ne'] at h₃
  unfold c at *
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right h₂ (abs_nonneg ((n:ℝ)-i))]

end
end Tidal.Tally
