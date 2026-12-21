import Tidal.Summits.Remaining

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Summits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}
open Sharp Passage
variable {ι : Type} {s : Scale ι} {b f g l r : ι → ℝ} {x y : s.K}
open Duration
variable {o : Orbit} {F : ℝ → ℝ}


variable {K : ℝ}

theorem bounded (h : Tail o C) (ht : o.a ≤ t) (hK : 0 < K)
    (hl : lower o t ≤ K*u) (hu : u ≤ 8/3*o.R t) :
    0 < u ∧ Duration.Range (Duration.B C 0+|log K|) (o.T t) (-log u) := by
  have hp := pos_of_mul_pos_right ((lower_pos ht).trans_le hl) hK.le
  have hb := (lapse_limits h ht 0).1.trans (lapse_limits h ht 0).2
  have hh := hb.trans (le_mul_of_one_le_left (o.rpos ht).le (by norm_num : 1 ≤ (8:ℝ)/3))
  have lo := (logarithmic h ht hh le_rfl).1
  have hi := (logarithmic h ht le_rfl hh).2
  have he := log_le_log (lower_pos ht) hl
  rw [log_mul hK.ne' hp.ne'] at he
  have hn := one_le_mul_of_one_le_of_one_le (one_le_two.trans (h.large t ht).1)
    (one_le_pow₀ (log_ge_one h ht) (n := 3))
  refine ⟨hp,lo.trans (neg_le_neg (log_le_log hp hu)),?_⟩
  linarith only [he,hi,le_abs_self (log K),le_mul_of_one_le_right (abs_nonneg (log K)) hn]

theorem ratio_of_range (h : Tail o C) (hK : 0 < K) (d : ℝ)
    (hf : ∀ᶠ t in atTop, Duration.Range K (o.T t) (F t)) :
    Tendsto (fun t => log (d+F t)/log (o.T t)) atTop (𝓝 1) := by
  have ht := tendsto_log_atTop.comp o.T_atTop
  have hd := (ht.const_div_atTop (4*(1+|d|)+K)).add
    ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul 3)
  rw [mul_zero,add_zero] at hd
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hd
  filter_upwards [hf,eventually_ge_atTop o.a,o.T_atTop.eventually (eventually_ge_atTop (4*(1-d)))]
    with t hy ha hb
  have hv := zero_lt_one.trans_le (log_ge_one h ha)
  have hw := dial_bound h ha hK hy d
  rw [dial,max_eq_right (by linarith only [hy.1,hb] : 1 ≤ d+F t)] at hw
  change ‖_/_-1‖ ≤ _/log (o.T t) + 3*(log (log (o.T t))/log (o.T t))
  rw [norm_eq_abs,div_sub_one hv.ne',abs_div,abs_of_pos hv,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hw hv.le

theorem ratio_limit (h : Tail o C) (hK : 0 < K) (hτ : 0 < τ)
    (hf : ∀ᶠ t in atTop, lower o t ≤ K*F t ∧ F t ≤ 8/3*o.R t) :
    Tendsto (fun t => log (log (τ/F t))/log (o.T t)) atTop (𝓝 1) := by
  have hl := (hf.and (eventually_ge_atTop o.a)).mono fun _ hi =>
    bounded h hi.2 hK hi.1.1 hi.1.2
  refine (ratio_of_range h (by unfold Duration.B; positivity : 0 < Duration.B C 0+|log K|)
    (log τ) (F := fun t => -log (F t)) (hl.mono fun _ hi => hi.2)).congr' ?_
  filter_upwards [hl] with t ht
  rw [log_div hτ.ne' ht.1.ne',sub_eq_add_neg]

end
end Tidal.Summits
