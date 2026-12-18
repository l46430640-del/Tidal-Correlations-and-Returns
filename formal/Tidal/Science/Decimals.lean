import Tidal.Ranks.Branches
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section


/-! All the decimal approximations used for the limiting rates and
frequencies, with rational outward bounds. -/

theorem per_digit : log 10/Entropy.h ∈ Ioo (0.97027010:ℝ) 0.97027013 := by
  have hl : 2.3025850926 < log 10 := by
    rw [log_ten_eq]; linarith only [log_two_gt_d9,log_five_gt_d9]
  have hu : log 10 < 2.3025850934 := by
    rw [log_ten_eq]; linarith only [log_two_lt_d9,log_five_lt_d9]
  have hn : 0 < log 10 := by linarith
  rw [mem_Ioo,Entropy.h,div_div_eq_mul_div,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · have hπ := pow_le_pow_left₀ pi_pos.le pi_lt_d20.le 2
    have ht := mul_le_mul hl.le log_two_gt_d9.le (by norm_num) hn.le
    linarith only [hπ,ht]
  have hπ := pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 2
  have ht := mul_le_mul hu.le log_two_lt_d9.le (log_pos one_lt_two).le (by norm_num)
  linarith only [hπ,ht]

theorem selected_percentage :
    100*Ranks.share ∈ Ioo (26.3034:ℝ) 26.3035 ∧
    100*Ranks.share^2 ∈ Ioo (6.9187:ℝ) 6.9188 := by
  have he : log (6/5) = log 2+log 3-log 5 := by
    rw [log_div (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
    norm_num
  have hs : Ranks.share ∈ Ioo (0.26303440:ℝ) 0.26303442 := by
    rw [mem_Ioo,Ranks.share,he,lt_div_iff₀ (log_pos one_lt_two),div_lt_iff₀ (log_pos one_lt_two)]
    constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,
      log_five_gt_d9,log_five_lt_d9]
  have hh : 0 ≤ Ranks.share := le_trans (by norm_num) hs.1.le
  have hl := pow_le_pow_left₀ (by norm_num) hs.1.le 2
  have hu := pow_le_pow_left₀ hh hs.2.le 2
  simp only [mem_Ioo]
  constructor <;> constructor <;> linarith only [hl,hu,hs.1,hs.2]

theorem memory_decimal : Ranks.memory ∈ Ioo (0.1865907:ℝ) 0.1865909 := by
  have hl : 1.41421356 < √(2:ℝ) :=
    (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hu : √(2:ℝ) < 1.41421357 :=
    (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have ha := sum_range_le_log_div (x := 0.06457745) (by norm_num) (by norm_num) 3
  have hb := log_div_le_sum_range_add (x := 0.06457746) (by norm_num) (by norm_num) 3
  have he := log_le_log (by norm_num : (0:ℝ) < (1+0.06457745)/(1-0.06457745))
    (show (1+0.06457745)/(1-0.06457745) ≤ (2+√2)/3 by linarith)
  have hf := log_le_log (by positivity : (0:ℝ) < (2+√2)/3)
    (show (2+√2)/3 ≤ (1+0.06457746)/(1-0.06457746) by linarith)
  norm_num [Finset.sum_range_succ] at ha hb he hf
  rw [mem_Ioo,Ranks.memory,lt_div_iff₀ (log_pos one_lt_two),div_lt_iff₀ (log_pos one_lt_two)]
  constructor
  · linarith only [log_two_lt_d9,ha,he]
  linarith only [log_two_gt_d9,hb,hf]

end
end Tidal.Letter
