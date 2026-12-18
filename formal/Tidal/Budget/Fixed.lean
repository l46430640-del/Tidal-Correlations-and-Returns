import Tidal.Budget.Price
import Tidal.Selection.Powers

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section

/-- The coefficient of log log m for W charged rounds is 2W plus a
universal constant. Any fixed additive offset in the budget is allowed. -/
theorem fixed_cost {W : ℕ} (hw : 1 ≤ W) (b : ℝ) :
    ∀ᶠ m in atTop, (W:ℝ) ≤ log m ∧
      2*log m+(2*W+16)*log (log m)+b ∈ Icc (reading m W) m := by
  have h₀ : 1 ≤ (W:ℝ) := by exact_mod_cast hw
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (W:ℝ)),
    tendsto_log_atTop.eventually (eventually_ge_atTop b),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (32*W-b:ℝ)),
    Selection.log_dominated 1 (2*W+19)] with m h₁ h₂ h₃ h₄
  change 32*W-b ≤ log (log m) at h₃
  rw [pow_one] at h₄
  have hp := zero_lt_one.trans_le h₀
  have hl := hp.trans_le h₁
  have hu := log_le_log (div_pos hl hp) (div_le_self hl.le h₀)
  refine ⟨h₁,?_,?_⟩
  · unfold reading
    linarith only [h₃,mul_le_mul_of_nonneg_left hu hp.le]
  linarith only [h₂,h₄,log_le_sub_one_of_pos hl,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hl) hp.le,h₀]

end
end Tidal.Budget
