import Tidal.Mixing.Kernel

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section

/-- The sum of the Jacobians of a terminal interval of inverse branches. -/
def squares (x : ℝ) := ∑' n : ℕ, 1/(x+n)^2

def approx (k x : ℝ) := 2*k*(2*x-1)/(k*(2*x-1)^2+1)

variable {x k : ℝ}

theorem squares_sum (hx : 1 ≤ x) : HasSum (fun n : ℕ => 1/(x+n)^2) (squares x) := by
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine (hs.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)).hasSum
  push_cast
  gcongr 2
  linarith

private theorem step (hk : 0 < k) (hx : 1 ≤ x) :
    1/x^2 - (approx k x - approx k (x+1)) =
    (4*k*(3-k)*x^2+(k+1)^2)/(x^2*(k*(2*x-1)^2+1)*(k*(2*(x+1)-1)^2+1)) := by
  have : 0 < x := by linarith
  unfold approx
  field_simp
  ring

private theorem vanish (hk : 0 < k) (x : ℝ) :
    Tendsto (fun n : ℕ => approx k (x+n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2*(x+n)-1) atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1-2*x))] with n hn
    linarith
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop ht)
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    unfold approx
    positivity
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  unfold approx
  field_simp
  linarith

theorem bounds (hx : 2 ≤ x) : squares x ∈ Icc (approx 3 x) (approx 4 x) := by
  have h (n : ℕ) : 2 ≤ x + n := hx.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hp := (squares_sum (show 1 ≤ x by linarith)).tendsto_sum_nat
  have hv (k : ℝ) (hk : 0 < k) :
      Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (approx k (x+i) - approx k (x+(i+1:ℕ))))
        atTop (𝓝 (approx k x)) := by
    simp_rw [Finset.sum_range_sub' (fun i : ℕ => approx k (x+i))]
    simpa using tendsto_const_nhds (x := approx k x) |>.sub (vanish hk x)
  constructor
  · refine le_of_tendsto_of_tendsto (hv 3 (by norm_num)) hp
      (Eventually.of_forall fun n => Finset.sum_le_sum fun i _ => ?_)
    push_cast
    rw [← add_assoc,← sub_nonneg,step (by norm_num) (show 1 ≤ x+i by linarith [h i])]
    norm_num
    positivity
  refine le_of_tendsto_of_tendsto hp (hv 4 (by norm_num))
    (Eventually.of_forall fun n => Finset.sum_le_sum fun i _ => ?_)
  push_cast
  rw [← add_assoc,← sub_nonpos,step (by norm_num) (show 1 ≤ x+i by linarith [h i])]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [h i]) (by positivity)

end
end Tidal.Alternation
