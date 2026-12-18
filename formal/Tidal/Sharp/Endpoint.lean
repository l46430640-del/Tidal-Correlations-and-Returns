import Tidal.Sharp.Tail

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

/-- At a restart, optimize the exponent for this value of area time.
The inequality persists at every later section since log(t)/t decreases. -/
theorem large_tail (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, let α := 2-9*log T/T
      1 ≤ α ∧ ∀ t ≥ T, Train.Large C α t := by
  filter_upwards [Train.large_enough le_rfl one_lt_two C,
    eventually_gt_atTop 336,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Selection.log_dominated 1 9] with T h ht hl he
  have hp : 0 < T := by linarith
  rw [pow_one] at he
  have hα : 1 ≤ 2-9*log T/T := by linarith only [(div_le_one hp).mpr he]
  refine ⟨hα,fun t h₁ => ?_⟩
  obtain ⟨hs,hc,hb,_,hf⟩ := h t h₁
  have hx := hp.trans_le h₁
  refine ⟨hs,hc,hb,?_,hf.trans_le (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα hx.le))⟩
  have hd := log_le_sub_one_of_pos (div_pos hx hp)
  rw [log_div hx.ne' hp.ne',← div_self hp.ne',← sub_div,le_div_iff₀ hp] at hd
  have hu : 9*log t ≤ (2-(2-9*log T/T))*t := by
    rw [sub_sub_cancel,div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [hd,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h₁)]
  refine lt_of_lt_of_le ?_ (exp_le_exp.mpr hu)
  rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num,← log_pow,exp_log (pow_pos hx _),pow_succ t 8,mul_comm _ t]
  exact mul_lt_mul_of_pos_right (ht.trans_le h₁) (pow_pos hx _)

theorem endpoint (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ (a : Train) (j : ℕ), a.Good C → a.T j = T →
      |Shadow.phase a.r j - a.r j| ≤ exp (-(2*T-9*log T)) := by
  filter_upwards [large_tail C,eventually_gt_atTop 0] with T h ht a j g hj
  have late : (suffix a j).Late C (2-9*log T/T) :=
    ⟨suffix_good g j,h.1,by change ∀ t ≥ a.T j, _; rw [hj]; exact h.2⟩
  have he := late.shadow 0
  rw [suffix_phase] at he
  change |Shadow.phase a.r j - a.r j| ≤ exp (-((2-9*log T/T)*a.T j)) at he
  rwa [hj,sub_mul,div_mul_cancel₀ _ ht.ne'] at he

end
end Tidal.Sharp
