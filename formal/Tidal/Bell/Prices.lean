import Tidal.Bell.Clock

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter

theorem later {δ d C σ t l : ℝ} {u : Flux.Base} {D : Set ℝ}
    (p : Family δ d C σ l t u D) (w : ℕ) :
    Tendsto (roundAt u l D w) (𝓝[D] 0) atTop := by
  have ht := m_top.mono_left (nhdsWithin_mono 0 p.selection.law.positive)
  have hv := (tendsto_log_atTop.comp ht).const_mul_atTop (by norm_num : (0:ℝ) < 2)
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [hv.eventually (eventually_ge_atTop (n:ℝ)),(timing p w).2] with ε he hi
  exact Nat.cast_le.mp (he.trans hi)

theorem price_le (c b : ℝ) : ∀ᶠ a in atTop, price c b a ≤ 3*log (Resolution.count a) := by
  have ht : Tendsto Resolution.count atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  have hu := tendsto_log_atTop.comp ht
  have hv := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hu).const_mul c).add
    (hu.const_div_atTop b)
  rw [mul_zero,zero_add] at hv
  filter_upwards [hv.eventually_le_const zero_lt_one] with a he
  simp only [Function.comp_apply,id_eq,← mul_div_assoc,← add_div,
    div_le_iff₀ (log_pos (Resolution.count_gt a)),one_mul] at he
  unfold price
  linarith only [he]

theorem increasing (c b : ℝ) : ∀ᶠ a in atTop, ∀ i ≤ a, price c b i ≤ price c b a := by
  have ht : Tendsto Resolution.count atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  have hu := tendsto_log_atTop.comp ht
  have hv := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hu).const_mul (-c)
  rw [mul_zero] at hv
  filter_upwards [hv.eventually_le_const zero_lt_one,hu.eventually (eventually_ge_atTop (-c))]
    with a he ha i hi
  have hp := log_pos (Resolution.count_gt a)
  simp only [Function.comp_apply,id_eq,← mul_div_assoc,
    div_le_iff₀ hp,one_mul] at he
  have h₁ := log_pos (Resolution.count_gt i)
  have h₂ := log_le_log (zero_lt_one.trans (Resolution.count_gt i))
    (show Resolution.count i ≤ Resolution.count a by unfold Resolution.count; gcongr)
  have h₃ := log_le_log h₁ h₂
  unfold price
  by_cases hc : 0 ≤ c
  · linarith only [h₂,mul_le_mul_of_nonneg_left h₃ hc]
  by_cases hh : 2*log (Resolution.count i) ≤ log (Resolution.count a)
  · linarith only [he,hh,mul_nonpos_of_nonpos_of_nonneg (not_le.mp hc).le
      (log_pos (Resolution.log_count i)).le]
  have hr := log_le_sub_one_of_pos (div_pos hp h₁)
  rw [log_div hp.ne' h₁.ne',le_sub_iff_add_le,le_div_iff₀ h₁] at hr
  have hs : -c ≤ 2*log (Resolution.count i) := ha.trans (not_le.mp hh).le
  nlinarith only [hr,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h₃)]

/-- No regularity of the surplus is required. -/
def drifting (f : ℕ → ℝ) (b : ℝ) (a : ℕ) := price (f a) b a

theorem dominates {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (c b : ℝ) :
    ∀ᶠ a in atTop, price c b a ≤ drifting f b a := by
  filter_upwards [hf.eventually (eventually_ge_atTop c)] with a ha
  unfold drifting price
  gcongr
  exact (log_pos (Resolution.log_count a)).le

end
end Tidal.Bell
