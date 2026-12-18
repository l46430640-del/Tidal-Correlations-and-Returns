import Tidal.Budget.Buffer
import Tidal.Grid.Places

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open Crossover

/-- For any diverging allowance L in units of log log m, choose a
stride tending to infinity and a sublogarithmic sample bound. -/
def allowance (L : ℝ → ℝ) (m : ℝ) := min (L m/256) (log (log m))
def factor (L : ℝ → ℝ) (m : ℝ) := Resolution.count (tune m (allowance L m))
def warning (L : ℝ → ℝ) (m : ℝ) := log m/factor L m

variable {L : ℝ → ℝ}

private theorem grows (hL : Tendsto L atTop atTop) : Tendsto (allowance L) atTop atTop := by
  refine tendsto_atTop.mpr fun x => ?_
  filter_upwards [(hL.atTop_div_const (by norm_num : (0:ℝ) < 256)).eventually
    (eventually_ge_atTop x),(tendsto_log_atTop.comp tendsto_log_atTop).eventually
      (eventually_ge_atTop x)] with m h₁ h₂ using le_min h₁ h₂

theorem factor_top (hL : Tendsto L atTop atTop) : Tendsto (factor L) atTop atTop := by
  refine tendsto_atTop.mpr fun x => ?_
  filter_upwards [(grows hL).eventually (eventually_gt_atTop 0),
    tendsto_log_atTop.eventually (Selection.log_dominated 1 (max x 1))]
    with m hm hh
  rw [pow_one] at hh
  have h : x ≤ log m/allowance L m := by
    rw [le_div_iff₀ hm]
    exact (mul_le_mul (le_max_left x 1) (min_le_right ..) hm.le
      (zero_le_one.trans (le_max_right ..))).trans hh
  apply h.trans
  unfold factor Resolution.count tune
  push_cast
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (by norm_num))

theorem bounds (hL : Tendsto L atTop atTop) :
    ∀ᶠ m in atTop, allowance L m/6 ≤ warning L m ∧ warning L m ≤ allowance L m := by
  filter_upwards [(grows hL).eventually (eventually_gt_atTop 0),
    tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with m hm hl
  have hs : allowance L m ≤ log m := le_trans (min_le_right ..)
    (by linarith only [log_le_sub_one_of_pos hl])
  have hf : 0 < factor L m := zero_lt_one.trans (Resolution.count_gt _)
  rw [warning,le_div_iff₀ hf,div_le_iff₀ hf]
  unfold factor Resolution.count tune
  push_cast
  have ht := Nat.ceil_lt_add_one (div_nonneg hl.le hm.le)
  constructor
  · linarith only [hs,mul_lt_mul_of_pos_right ht hm,div_mul_cancel₀ (log m) hm.ne']
  linarith only [hm,mul_le_mul_of_nonneg_right (Nat.le_ceil (log m/allowance L m)) hm.le,
    div_mul_cancel₀ (log m) hm.ne']

theorem warning_top (hL : Tendsto L atTop atTop) : Tendsto (warning L) atTop atTop :=
  tendsto_atTop_mono' _ ((bounds hL).mono fun _ h => h.1)
    ((grows hL).atTop_div_const (by norm_num : (0:ℝ) < 6))

theorem affordable (hL : Tendsto L atTop atTop) :
    ∀ᶠ m in atTop, factor L m ≤ log m ∧ price (factor L m)*log m ≤ m ∧
      price (factor L m)*log m ≤ 2*log m+L m*log (log m) := by
  filter_upwards [(warning_top hL).eventually (eventually_ge_atTop 1),
    (price_limit.comp (factor_top hL)).eventually_le_const (by norm_num : (2:ℝ) < 3),
    Selection.log_dominated 1 3,bounds hL] with m hw hp hm he
  have ht : 1 < factor L m := Resolution.count_gt _
  have hf := zero_lt_one.trans ht
  have hh := (one_le_div hf).mp hw
  rw [pow_one] at hm
  refine ⟨hh,(mul_le_mul_of_nonneg_right hp (hf.le.trans hh)).trans hm,?_⟩
  rw [price,add_mul,add_le_add_iff_left,
    show 256*(log (factor L m)/factor L m)*log m =
      256*warning L m*log (factor L m) by unfold warning; ring]
  have h₁ : 256*warning L m ≤ L m := by linarith only [he.2.trans (min_le_left ..)]
  exact mul_le_mul h₁ (log_le_log hf hh) (log_pos ht).le
    (le_trans (by linarith only [hw]) h₁)

theorem places {x : ℝ} {Y : ℝ → ℝ} {D : Set ℝ} {R : ℕ}
    (hL : Tendsto L atTop atTop) (ht : Track x Y D) (hR : 1 < R) :
    Tendsto (fun ε => (Grid.places R (price (factor L (m ε))*log (m ε)):ℝ)/
      (log (gap x (Y ε))/log R)) (𝓝[D] 0) (𝓝 2) := by
  have hl := m_top.mono_left (nhdsWithin_mono 0 ht.positive)
  apply Grid.common ht hR _ two_pos
  refine (price_limit.comp ((factor_top hL).comp hl)).congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 1)] with ε hε
  exact (mul_div_cancel_right₀ _ (log_pos hε).ne').symm

end
end Tidal.Budget
