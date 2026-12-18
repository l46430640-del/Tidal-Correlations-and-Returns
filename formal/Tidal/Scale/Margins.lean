import Tidal.Scale.Interval

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {x y a b : ℝ} {n k : ℕ}

theorem D_le (x : ℝ) (n : ℕ) (ha : a ≤ 1) : D x n a ≤ W x n := by
  unfold W D gaussDenom
  gcongr
  exact (gaussDenoms_bounds ..).2.1

theorem advance (hx : Point x) (n : ℕ) :
    D x (n+1) (gaussMap^[n+1] x) * gaussMap^[n] x = D x n (gaussMap^[n] x) := by
  have hd : (digits x n : ℝ) + gaussMap^[n+1] x = 1/gaussMap^[n] x := by
    rw [hx.reciprocal,hx.nat_digit]
  unfold D
  rw [gaussDenom_succ _ _ (hx.iter (n+1)).1.1.le,gaussInv,hd,one_div_one_div,
    mul_assoc,one_div,inv_mul_cancel₀ (hx.iter _).1.1.ne',mul_one]

theorem space_inside (hx : Point x) (n : ℕ) :
    let u := gaussMap^[n] x
    let v := gaussMap^[n+1] x
    u*v ≤ u ∧ u*v ≤ 1-u ∧ 3/2 * len x (n+2) ≤ (u*v)/(D x n u*W x n) := by
  intro u v
  have hu := (hx.iter n).1
  have hv := (hx.iter (n+1)).1
  refine ⟨mul_le_of_le_one_right hu.1.le hv.2.le,?_,?_⟩
  · have h : (1:ℝ) ≤ digit x n := by rw [← hx.nat_digit]; exact_mod_cast (digits x n).pos
    have he : (digit x n + v)*u = 1 := by
      rw [show (digit x n:ℝ) + v = 1/u from (hx.reciprocal n).symm,one_div,inv_mul_cancel₀ hu.1.ne']
    linarith only [he,mul_le_mul_of_nonneg_right h (show 0 ≤ u from hu.1.le)]
  have hd : D x n u = D x (n+2) (gaussMap^[n+2] x) * (u*v) := by
    rw [mul_comm u v,← mul_assoc,advance hx (n+1),advance hx]
  have hm : 0 < u*v := mul_pos hu.1 hv.1
  rw [hd,mul_comm _ (u*v),mul_assoc,div_mul_cancel_left₀ hm.ne',volume_eq]
  have hp := W_pos x (n+2)
  have hq := Q_pos x (n+2)
  have h₁ := W_pos x n
  have h₂ := D_pos x (n+2) (hx.iter (n+2)).1.1.le
  have h₃ := mul_le_mul (denom_two x n) (D_le x (n+2) (hx.iter (n+2)).1.2.le) h₂.le hq.le
  field_simp
  linarith only [h₃]

/-- Both endpoints of the current cylinder are protected by the next
two counts. -/
theorem margins (hx : Point x) (n : ℕ) :
    3/2 * len x (n+2) ≤ (-1:ℝ)^n*(x - branch x n 0) ∧
    3/2 * len x (n+2) ≤ (-1:ℝ)^n*(branch x n 1 - x) := by
  let u := gaussMap^[n] x
  have hp : 0 < u := (hx.iter n).1.1
  have hq : branch x n u = x := hx.prefix n
  obtain ⟨h₁,h₂,hb⟩ := space_inside hx n
  have hl := prefix_difference x n le_rfl hp.le
  have hr := prefix_difference x n hp.le zero_le_one
  rw [hq,sub_zero,D_zero,mul_comm (Q x n)] at hl
  rw [hq] at hr
  rw [hl,hr]
  have hs := D_pos x n hp.le
  refine ⟨hb.trans ?_,hb.trans (div_le_div_of_nonneg_right h₂ (mul_pos hs (W_pos ..)).le)⟩
  exact div_le_div₀ hp.le h₁ (mul_pos hs (Q_pos ..))
    (mul_le_mul_of_nonneg_left (denom_one x n).1 hs.le)

theorem inside (hx : Point x) (he : |x-y| < 3/2 * len x (n+2)) : y ∈ cyl x n := by
  obtain ⟨ha,hb⟩ := margins hx n
  obtain ⟨hl,hr⟩ := abs_lt.mp he
  rcases neg_one_pow_eq_or ℝ n with h|h <;> rw [h] at ha hb
  · exact intermediate_value_Ioo zero_le_one (continuous_branch x n le_rfl)
      (show y ∈ _ from ⟨by linarith,by linarith⟩)
  exact intermediate_value_Ioo' zero_le_one (continuous_branch x n le_rfl)
    (show y ∈ _ from ⟨by linarith,by linarith⟩)

/-- The two protected intervals cannot intersect. -/
theorem protected_sum (hx : Point x) (hy : Point y) (hd : digit x n ≠ digit y n) :
    3/2 * (len x (n+3) + len y (n+3)) ≤ |x-y| := by
  have h (z : ℝ) := mul_pos (show (0:ℝ) < 3/2 by norm_num) (len_pos z (n+3))
  rw [mul_add,← Real.dist_eq,← disjoint_ball_ball_iff (h x) (h y),disjoint_left]
  intro z hg ht
  rw [Metric.mem_ball,dist_comm,Real.dist_eq] at hg ht
  exact hd ((Watch.cylinder_step hx (inside (n := n+1) hx hg) (Nat.lt_succ_self n)).2.2.2.symm.trans
    (Watch.cylinder_step hy (inside (n := n+1) hy ht) (Nat.lt_succ_self n)).2.2.2)

end
end Tidal.Scale
