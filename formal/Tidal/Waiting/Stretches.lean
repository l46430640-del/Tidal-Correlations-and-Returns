import Tidal.Waiting.Moving

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Waiting
noncomputable section
open scoped NNReal

open BianchiIX Real Entropy Deviation
open scoped ENNReal
variable {x : ℝ} {k n a m : ℕ}

def run (d : ℕ+) (n : ℕ) := word (gaussCode fun _ => d) n

theorem long (d : ℕ+) (hd : (d:ℝ) ≤ 2) (n : ℕ) :
    1/(2*((3:ℝ)^n)^2) ≤ mass (run d n) := by
  let x := gaussCode fun _ => d
  have hh (m : ℕ) : Q x m ≤ 3^m := by
    induction m with
    | zero => rw [pow_zero]; exact le_refl 1
    | succ m ih =>
      have he : digits x = fun _ => d := digits_code _
      refine (Q_step x m).2.trans ?_
      rw [he,pow_succ,mul_comm (3^m)]
      exact mul_le_mul (by linarith only [hd]) ih (Q_pos ..).le (by norm_num)
  have hp := Q_pos x n
  rw [run,size]
  exact (one_div_le_one_div_of_le (by positivity : 0 < 2*Q x n^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Q_pos ..).le (hh n) 2)
      (by norm_num))).trans (len_bounds ..).1

theorem date {i : ℕ} {d : ℕ+} (hd : (d:ℝ) ≤ 2) (hn : 32 ≤ n)
    (hi : (i:ℝ) ≤ 4*log n/mass (run d n)) : log (n+i*n:ℕ) ≤ 4*n := by
  have hn' : 32 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 1 ≤ (n:ℝ) := by linarith
  have hq := zero_lt_one.trans_le hp
  have hr := hi.trans (div_le_div_of_nonneg_left
    (mul_nonneg (by norm_num) (log_nonneg hp)) (by positivity) (long d hd n))
  rw [div_div_eq_mul_div,div_one] at hr
  have hl : (n:ℝ)+i*n ≤ 9*(n:ℝ)^2*(3^n)^2 := by
    have hm : (n:ℝ) ≤ (n:ℝ)^2*(3^n)^2 :=
      (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith).trans
        (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ (by norm_num))))
    have hh := log_le_sub_one_of_pos hq
    linarith only [mul_le_mul_of_nonneg_right hr hq.le,hm,
      mul_le_mul_of_nonneg_right (show log n ≤ n by linarith only [hh])
        (by positivity : 0 ≤ (n:ℝ)*(3^n)^2)]
  have hs (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : log x ≤ y-1+x/y-1 := by
    have hh := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne'] at hh
    linarith only [hh,log_le_sub_one_of_pos hy]
  push_cast
  refine (log_le_log (by positivity) hl).trans ?_
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_pow,log_pow]
  push_cast
  linarith only [hn',log_le_sub_one_of_pos (show (0:ℝ) < 9 by norm_num),
    hs n 4 hq (by norm_num),mul_le_mul_of_nonneg_left
      (hs 3 2 (by norm_num) (by norm_num)) hq.le]

end
end Tidal.Waiting
