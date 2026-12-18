import Tidal.Calibration.Series

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical
open BianchiIX

open Watch Entropy
variable {a : Train} {θ : ℝ → ℝ} {j : ℕ → ℕ} {x C δ : ℝ} {w : Duration.Schedule a j}

/-- Even the smallest possible continuants force exponential
growth. No ergodic hypothesis is needed for calibration. -/
theorem minimum (x : ℝ) (k : ℕ) : ((k:ℝ)-1)*log 2 ≤ time x k := by
  have h1 : 2^(k/2)*Q x 0 ≤ Q x k := (Q_growth x 0 _).trans (Q_mono x (by omega))
  have he := log_le_log (mul_pos (by positivity) (Q_pos x 0)) h1
  rw [log_mul (by positivity) (Q_pos x 0).ne',log_pow] at he
  have hi : (k:ℝ) ≤ 2*((k/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : k ≤ 2*(k/2)+1)
  unfold time
  linarith only [he,log_nonneg (Q_lower x 0),mul_le_mul_of_nonneg_right hi
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem earlier_clock (hc : Timing.Chain a x j C) (k : ℕ) :
    time x k ≤ 2*log (tape a j k) + 2*log (a.T 0)+35 := by
  have hi := first_two hc k
  have he := (hc.step (j k-1)).1
  rw [Nat.sub_add_cancel (by omega)] at he
  have hp := zero_lt_one.trans (hc.time_gt (j k-1))
  have hh : 1/(a.T (j k-1))^2 ≤ a.H (j k-1) :=
    ((div_le_iff₀ (by positivity)).mpr (hc.late.speed _)).trans (a.vlt _).le
  have hl := log_le_log (by positivity) hh
  rw [log_div one_ne_zero (by positivity),log_one,log_pow] at hl
  push_cast at hl
  unfold tape
  linarith only [he,hl,(abs_le.mp (hc.energy_time k)).2,log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<3)]

theorem exponential (hc : Timing.Chain a x j C) :
    ∀ᶠ k : ℕ in atTop, exp (log 2/4*k) ≤ tape a j k := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos ht)).eventually
    (eventually_ge_atTop (log 2+2*log (a.T 0)+35))] with k hk
  rw [← log_le_log_iff (exp_pos _) (show 0 < tape a j k from zero_lt_one.trans (hc.time_gt _)),log_exp]
  linarith only [hk,earlier_clock hc k,minimum x k]

theorem enough (hc : Timing.Chain a x j C) {c : ℝ} (hp : 0 < c) :
    ∀ᶠ k in atTop, decimal k ≤ c*tape a j k := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [exponential hc,eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    (dominates (by positivity : 0 < log 2/4) 1 (2*log 10/c))] with k he hk hm
  rw [pow_one,div_mul_eq_mul_div,div_lt_iff₀' hp] at hm
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold decimal
  linarith only [mul_le_mul_of_nonneg_left he hp.le,hm,mul_le_mul_of_nonneg_right h1
    (log_nonneg (by norm_num : (1:ℝ)≤10))]

theorem Record.accurate (r : Record a j θ w) (hc : Timing.Chain a x j C)
    (ha : Controlled a C) (h : complete a θ δ) (hd : 0 < δ) {f : ℕ → ℝ}
    (hf : ∀ᶠ k in atTop, |f k-estimate a θ w k| ≤ 1/10^(k+1)) : Accurate x decimal f := by
  obtain ⟨c,hc',he⟩ := sharp (f := fun k => estimate a θ w k - gaussMap^[k] x) hc ha (by
    intro s e
    obtain ⟨q,hv⟩ := r.values hc h hd e
    exact hv.decoded)
  apply accurate_of_error (tape_top hc) (half_lt_self hc') (enough hc (half_pos hc')) he
  exact hf.mono fun i hi => (decimal_radius i).symm ▸ hi

theorem estimate_rank (r : Record a j θ w) (k : ℕ) :
    (2:ℝ)^Ranks.rank (estimate a θ w k)-1 = estimate a θ w k := by
  have h := (Ranks.decoded (r.bit k).2.2).1.1
  have hh : 0 < estimate a θ w k := h
  have hl := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [Ranks.rank,rpow_def_of_pos two_pos,mul_div_cancel₀ _ hl,exp_log (by positivity)]
  ring

theorem Record.forecast (r : Record a j θ w) (hc : Timing.Chain a x j C)
    (ha : Controlled a C) (h : complete a θ δ) (hd : 0 < δ) (hx : Watch.Typical x)
    {f : ℕ → ℝ} (hf : ∀ᶠ k in atTop, |f k-estimate a θ w k| ≤ 1/10^(k+1)) :
    Tendsto (fun k => common future (f k) (1/10^(k+1))/((k:ℝ)+1))
      atTop (𝓝 (log 10/Entropy.h)) ∧
    ∀ᶠ k in atTop, let e := 1/(10:ℝ)^(k+1)
      let n := common future (f k) e
      n ∈ disputed future (f k) e ∧
      ∀ y ∈ input (f k) e, ∀ i < n, future y i = observed a θ w (k+(i+1)) := by
  have he := r.accurate hc ha h hd hf
  refine ⟨hx.decimals bit_read he,?_⟩
  filter_upwards [hx.full decimal_precision he bit_read] with k hk
  rw [decimal_radius] at hk
  refine ⟨hk.1,fun y hy i hi => ?_⟩
  rw [hk.2 y hy i hi,r.word hc h,future,add_comm k,← Function.iterate_add_apply]

end
end Tidal.Pulse
