import Tidal.Resolution.Edge

open Set Filter Topology Real
namespace Tidal.Grid
noncomputable section
open BianchiIX Entropy MeasureTheory

/-! Thin out the large digits just enough to miss all rounding
boundaries. The log and reciprocal of the same partial sum give
the divergent and convergent series. -/

def rate (i : ℕ) := Resolution.gauge 2 (i+1)
def scale (n : ℕ) := 1+∑ i ∈ Finset.range n, rate i
def thin (i : ℕ) := rate i/scale i
def loss (i : ℕ) := rate i/scale i^2

theorem rate_mem (i : ℕ) : rate i ∈ Ioc (0:ℝ) 1 :=
  Resolution.gauge_scale two_pos _

theorem rate_bound (i : ℕ) : (i+1:ℝ)*rate i ≤ 1 := by
  have hp := one_pos.trans (Resolution.count_gt (i+1))
  have hh := Resolution.log_count (i+1)
  rw [rate,Resolution.gauge,div_self two_ne_zero,rpow_one,← div_eq_mul_inv]
  apply (div_le_one (mul_pos hp (one_pos.trans hh))).mpr
  refine le_trans ?_ (le_mul_of_one_le_right hp.le hh.le)
  unfold Resolution.count
  push_cast
  linarith

theorem scale_one (i : ℕ) : 1 ≤ scale i :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (rate_mem j).1.le)

theorem scale_pos (i : ℕ) : 0 < scale i := zero_lt_one.trans_le (scale_one _)

theorem step (i : ℕ) : scale (i+1) = scale i+rate i := by
  rw [scale,scale,Finset.sum_range_succ,add_assoc]

theorem large : Tendsto scale atTop atTop := by
  have hd : ¬Summable rate := fun h =>
    lt_irrefl _ ((Resolution.gauge_sum two_pos).mp ((summable_nat_add_iff 1).mp h))
  exact tendsto_atTop_mono (f := fun n => ∑ i ∈ Finset.range n, rate i)
    (fun _ => le_add_of_nonneg_left zero_le_one)
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (rate_mem i).1.le)).mp hd)

theorem thin_mem : Resolution.Scale thin := fun i =>
  ⟨div_pos (rate_mem _).1 (scale_pos _),
    (div_le_one (scale_pos i)).mpr ((rate_mem i).2.trans (scale_one i))⟩

theorem divergent : ¬Summable thin := by
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (thin_mem i).1.le)]
  apply tendsto_atTop_mono _ (tendsto_log_atTop.comp large)
  intro n
  have he (i : ℕ) : log (scale (i+1))-log (scale i) ≤ thin i := by
    have hp := scale_pos i
    rw [← log_div (scale_pos _).ne' hp.ne']
    refine (log_le_sub_one_of_pos (div_pos (scale_pos _) hp)).trans_eq ?_
    rw [step,add_div,div_self hp.ne',add_comm,add_sub_cancel_right,thin]
  have ht := Finset.sum_le_sum (s := Finset.range n) fun i _ => he i
  rw [Finset.sum_range_sub (fun i => log (scale i))] at ht
  simpa only [Function.comp_apply,scale,Finset.range_zero,Finset.sum_empty,add_zero,log_one,sub_zero] using ht

theorem saved : Summable loss := by
  have he (i : ℕ) : loss i ≤ 2/scale i-2/scale (i+1) := by
    have hp := scale_pos i
    have hq := (rate_mem i).1
    have hv := (rate_mem i).2.trans (scale_one i)
    rw [loss,step]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hv hq.le]
  refine summable_of_sum_range_le (c := 2/scale 0)
    (fun i => div_nonneg (rate_mem i).1.le (sq_nonneg _)) fun n => ?_
  refine (Finset.sum_le_sum fun i _ => he i).trans ?_
  rw [Finset.sum_range_sub']
  exact sub_le_self _ (div_nonneg two_pos.le (scale_pos _).le)

theorem jumps : ∀ᵐ x ∂phase, ∃ᶠ i in atTop, 1/thin i < digit x i :=
  Resolution.exceed thin_mem divergent one_pos

end
end Tidal.Grid
