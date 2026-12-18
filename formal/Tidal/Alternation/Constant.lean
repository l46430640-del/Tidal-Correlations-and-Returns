import Tidal.Alternation.Moment
import Mathlib.Analysis.Complex.ExponentialBounds

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open Spelling (rate)

theorem scale {x y a b : ℝ} (ha : 0 < a) (hy : 0 < y)
    (h : ∀ n : ℕ, a*x^n ≤ b*y^n) : x ≤ y := by
  by_contra! hi
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b/a) ((one_lt_div hy).mpr hi)
  rw [div_pow,div_lt_div_iff₀ ha (pow_pos hy _)] at hn
  linarith only [hn,h n]

theorem geometric (k : ℕ) :
    effort k ∈ Icc (effort 0*0.39557^k) (effort 0*0.39560^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_left_comm,mul_left_comm (effort 0)]
    exact ⟨(mul_le_mul_of_nonneg_left ih.1 (by norm_num)).trans (progress k).1,
      (progress k).2.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))⟩

theorem exponent : exp (-rate) ∈ Icc (0.39557:ℝ) 0.39560 := by
  have he (k : ℕ) := Spelling.exponential (k+1)
  have hl (k : ℕ) :
      effort k ∈ Icc (exp (-rate)/10*exp (-rate)^k)
        (24000*exp (-rate)*exp (-rate)^k) := by
    have hh := he k
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add,mul_comm (-rate),
      exp_nat_mul] at hh
    obtain ⟨hl,hu⟩ := compare k
    obtain ⟨hc,hd⟩ := Spelling.comparison (k+1)
    constructor <;> linarith only [hh.1,hh.2,hl,hu,hc,hd,
      show 0 ≤ exp (-rate)*exp (-rate)^k by positivity]
  have hp : 0 < effort 0 := (mul_pos (by norm_num) (Spelling.stationary_pos _)).trans_le
    (compare 0).1
  exact ⟨scale hp (exp_pos _) (fun k => (geometric k).1.trans (hl k).2),
    scale (by positivity) (by norm_num) (fun k => (hl k).1.trans (geometric k).2)⟩

theorem digits : rate ∈ Ioo (0.92735:ℝ) 0.92743 := by
  have hh := exp_pos (-rate)
  have h1 := log_le_log (by norm_num : (0:ℝ) < 0.39557) exponent.1
  have h2 := log_le_log hh exponent.2
  rw [log_exp] at h1 h2
  have h3 := sum_range_le_log_div (x := 0.11656989) (by norm_num) (by norm_num) 3
  have h4 := log_div_le_sum_range_add (x := 0.11660731) (by norm_num) (by norm_num) 3
  have h5 := log_le_log (by norm_num : (0:ℝ) < (1+0.11656989)/(1-0.11656989))
    (show (1+0.11656989)/(1-0.11656989) ≤ 1/(2*0.39560) by norm_num)
  have h6 := log_le_log (by norm_num : (0:ℝ) < 1/(2*0.39557))
    (show 1/(2*0.39557) ≤ (1+0.11660731)/(1-0.11660731) by norm_num)
  rw [one_div,log_inv,log_mul (by norm_num) (by norm_num)] at h5 h6
  norm_num [Finset.sum_range_succ] at h1 h2 h3 h4 h5 h6
  constructor <;> linarith only [h1,h2,h3,h4,h5,h6,log_two_gt_d9,log_two_lt_d9]

theorem per_decade : 2*log 10/rate ∈ Ioo (4.9655:ℝ) 4.9660 := by
  rw [mem_Ioo,log_ten_eq,lt_div_iff₀ Spelling.rate_pos,div_lt_iff₀ Spelling.rate_pos]
  constructor <;> linarith only [digits.1,digits.2,log_two_gt_d9,log_two_lt_d9,
    log_five_gt_d9,log_five_lt_d9]

end
end Tidal.Alternation
