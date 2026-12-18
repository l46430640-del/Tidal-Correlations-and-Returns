import Tidal.Streak.Alarm

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {x y a b : ℝ} {n k : ℕ}

/-- The denominators of the two endpoints are Q and W. -/
def D (x : ℝ) (n : ℕ) := gaussDenom (digits x) n
def W (x : ℝ) (n : ℕ) := D x n 1

theorem D_pos (x : ℝ) (n : ℕ) (ha : 0 ≤ a) : 0 < D x n a :=
  gaussDenom_pos _ _ ha

theorem W_pos (x : ℝ) (n : ℕ) : 0 < W x n := D_pos x n zero_le_one

theorem D_zero (x : ℝ) (n : ℕ) : D x n 0 = Q x n := by simp [D,gaussDenom,Q]

theorem volume_eq (x : ℝ) (n : ℕ) : len x n = 1/(Q x n*W x n) := by
  simp [len,gaussPrefixLength,Q,W,D,gaussDenom]

theorem prefix_difference (x : ℝ) (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (-1:ℝ)^n*(branch x n b-branch x n a) = (b-a)/(D x n a*D x n b) := by
  unfold branch D
  induction n generalizing a b with
  | zero => simp [digitPrefix,gaussWord,gaussDenom,gaussDenoms]
  | succ n ih =>
    have hd : 1 ≤ (digits x n:ℝ) := by exact_mod_cast (digits x n).pos
    rw [gaussWord_prefix_succ,gaussWord_prefix_succ,pow_succ,mul_right_comm,
      ih (gaussInv_pos hd ha).le (gaussInv_pos hd hb).le,
      gaussDenom_succ _ n ha,gaussDenom_succ _ n hb]
    have hu : 0 < (digits x n:ℝ)+a := by linarith
    have hv : 0 < (digits x n:ℝ)+b := by linarith
    rw [show gaussInv (digits x n) b-gaussInv (digits x n) a =
      (a-b)/(((digits x n:ℝ)+a)*((digits x n:ℝ)+b)) by unfold gaussInv; field_simp; ring]
    rw [div_div,div_mul_eq_mul_div]
    congr 1 <;> ring

theorem endpoint (x : ℝ) (n : ℕ) :
    (-1:ℝ)^n*(branch x n 1 - branch x n 0) = len x n := by
  rw [prefix_difference x n le_rfl zero_le_one,D_zero,sub_zero,volume_eq]
  rfl

theorem denom_one (x : ℝ) (n : ℕ) :
    Q x n ≤ W x n ∧ W x n ≤ Q x (n+1) ∧ W x n ≤ 2 * Q x n := by
  have hd : 1 ≤ (digits x n:ℝ) := by exact_mod_cast (digits x n).pos
  obtain ⟨hu,hv,hw⟩ := gaussDenoms_bounds (digits x) n
  have hm := mul_le_mul_of_nonneg_right hd (zero_le_one.trans hu)
  simp only [Q,W,D,gaussDenom,gaussDenoms,mul_one]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem advance_two (x : ℝ) (n : ℕ) :
    Q x n + W x n ≤ Q x (n+2) := by
  have hd : 1 ≤ (digits x (n+1):ℝ) := by exact_mod_cast (digits x (n+1)).pos
  change _ ≤ (digits x (n+1):ℝ)*Q x (n+1)+Q x n
  rw [add_comm (Q x n)]
  exact add_le_add_left ((denom_one x n).2.1.trans
    (le_mul_of_one_le_left (Q_pos ..).le hd)) _

theorem denom_two (x : ℝ) (n : ℕ) : 3/2*W x n ≤ Q x (n+2) := by
  linarith only [advance_two x n,(denom_one x n).2.2]

theorem halve (x : ℝ) (n : ℕ) : 2*len x (n+1) ≤ len x n := by
  have hp := Q_pos x n
  have hq := W_pos x n
  have ht := Q_pos x (n+1)
  have hv : W x (n+1) = Q x (n+1)+Q x n := by
    simp only [W,D,gaussDenom,mul_one]; rfl
  rw [volume_eq,volume_eq,hv]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (denom_one x n).2.1 hp.le,
    mul_le_mul_of_nonneg_left (Q_step x n).1 ht.le]

theorem decay (x : ℝ) (n k : ℕ) : 2^k*len x (n+k) ≤ len x n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (halve x _) (by positivity)).trans ih

end
end Tidal.Scale
