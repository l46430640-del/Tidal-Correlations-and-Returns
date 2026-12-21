import Tidal.Assembly.ForecastLaw

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Balance (index critical)

variable {δ d C σ α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {j R w : ℕ} {F : Set ℝ}

/-- The probability bounds refer to the actual discontinuities of
the forecast law, including the first one. -/
theorem error_scale (hj : 0 < j) :
    critical j ∈ Icc (0.5712*exp (-Spelling.rate*j)) (0.76015*exp (-Spelling.rate*j)) := by
  rw [Balance.critical_eq hj]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨hl,hu⟩ := Balance.price_range hj
  rw [Nat.cast_succ]
  obtain ⟨h₁,h₂⟩ := Alternation.calibrated_succ k
  constructor <;> linarith only [hl,hu,h₁,h₂]

private theorem constants :
    -0.605*Spelling.rate ≤ log 0.5712 ∧ log 0.76015 ≤ -0.295*Spelling.rate := by
  have hl := log_div_le_sum_range_add (x := 0.273) (by norm_num) (by norm_num) 3
  have hu := sum_range_le_log_div (x := 0.1362) (by norm_num) (by norm_num) 3
  have h₁ := log_le_log (by norm_num : (0:ℝ) < 1/0.5712)
    (show 1/0.5712 ≤ (1+0.273)/(1-0.273) by norm_num)
  have h₂ := log_le_log (by norm_num : (0:ℝ) < (1+0.1362)/(1-0.1362))
    (show (1+0.1362)/(1-0.1362) ≤ 1/0.76015 by norm_num)
  rw [one_div,log_inv] at h₁ h₂
  norm_num [Finset.sum_range_succ] at hl hu h₁ h₂
  constructor <;> linarith only [hl,hu,h₁,h₂,Alternation.digits.1,Alternation.digits.2]

theorem index_remainder (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    2*(index α:ℝ)-2*log (1/α)/Spelling.rate ∈ Icc (-1.21:ℝ) 1.41 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Balance.index_pos ha).ne'
  obtain ⟨hs,ht⟩ := (Balance.index_eq ha.1).mp hj
  have hl := (error_scale (Nat.succ_pos j)).1
  rw [Balance.critical_eq (Nat.succ_pos j)] at hl
  have hu : critical j ≤ 0.76015*exp (-Spelling.rate*j) := by
    rcases eq_or_ne j 0 with rfl|hn
    · norm_num [critical]
    exact (error_scale (Nat.pos_of_ne_zero hn)).2
  have h₁ := log_le_log (by positivity) (hl.trans hs)
  have h₂ := log_le_log ha.1 (ht.le.trans hu)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp,Nat.cast_succ] at h₁
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h₂
  rw [hj,Nat.cast_succ,one_div,log_inv]
  constructor <;> apply le_of_mul_le_mul_right _ Spelling.rate_pos <;>
    linarith only [h₁,h₂,constants.1,constants.2,
      div_mul_cancel₀ (2*(-log α)) Spelling.rate_pos.ne']

theorem ForecastLaw.remainder (h : N.ForecastLaw) (hR : 1 < R)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hf : N.Prices R w α F) :
    sInf F-2*w-2*log (1/α)/Spelling.rate ∈ Icc (-1.21:ℝ) 1.41 := by
  rw [h.prices hR ha hf,csInf_Ioi,mul_add,add_sub_cancel_left]
  exact index_remainder ha

theorem ForecastLaw.percent (h : N.ForecastLaw) (w : ℕ) :
    N.ExactPrice w (1/100) (2*w+10) := by
  have he (j : ℕ) : exp (-Spelling.rate*j) = exp (-Spelling.rate)^j := by
    rw [mul_comm,exp_nat_mul]
  have hl := (error_scale (show 0 < 4 by decide)).1
  have hu := (error_scale (show 0 < 5 by decide)).2
  rw [he 4] at hl
  rw [he 5] at hu
  have h₁ := pow_le_pow_left₀ (by norm_num) Alternation.exponent.1 4
  have h₂ := pow_le_pow_left₀ (exp_pos _).le Alternation.exponent.2 5
  have hk : (1/100:ℝ) ∈ Ico (Warning.error (4+1)) (Balance.critical 4) := by
    change (1/100:ℝ) ∈ Ico (Balance.critical 5) (Balance.critical 4)
    constructor <;> linarith only [hl,hu,h₁,h₂]
  convert h.step hk w using 1
  push_cast
  ring

end
end Tidal.Letter.Assembly
