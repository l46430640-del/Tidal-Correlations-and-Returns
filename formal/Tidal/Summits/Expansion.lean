import Tidal.Summits.Time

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


/-- Integrated expansion, with the additive constant fixed by the lapse. -/
def expansion (o : Orbit) (θ t : ℝ) := -log (lapse o t θ)

theorem derivative (ht : o.a ≤ t) (θ : ℝ) :
    HasDerivAt (expansion o θ) (tr (pose o t θ).rates) t := by
  have hp := (lapse_pos ht θ).ne'
  convert! ((dlapse ht θ).log hp).neg using 1
  field_simp

theorem lapse_limits (h : Tail o C) (ht : o.a ≤ t) (θ : ℝ) :
    lower o t ≤ lapse o t θ ∧ lapse o t θ ≤ o.R t := by
  have hu := (base_le h ht θ).trans ((o.n_lt ht).le.trans (third h ht))
  refine ⟨?_,(lapse_le h ht θ).trans (mul_le_of_le_one_left (o.rpos ht).le
    ((o.n_lt ht).le.trans (h.energy _ ht)))⟩
  linarith only [lower_le h ht θ,mul_le_mul_of_nonneg_left hu (lapse_pos ht θ).le]

theorem bracket (h : Tail o C) (ht : o.a ≤ t) (θ : ℝ) :
    o.T t ≤ expansion o θ t ∧
    expansion o θ t ≤ Duration.B C 0 * o.T t * log (o.T t)^3 := by
  obtain ⟨hu,hv⟩ := lapse_limits h ht θ
  exact ⟨neg_le_neg (log_le_log (lapse_pos ht θ) hv),
    (logarithmic h ht hu (hv.trans (le_mul_of_one_le_left (o.rpos ht).le (by norm_num)))).2⟩

theorem logs (h : Tail o C) (ht : o.a ≤ t) (θ : ℝ) :
    |log (expansion o θ t)-log (o.T t)| ≤ 8+8*|C|+3*log (log (o.T t)) := by
  obtain ⟨hl,hu⟩ := bracket h ht θ
  have hT := (h.large t ht).1
  have hr : Duration.Range (Duration.B C 0) (o.T t) (expansion o θ t) := ⟨by linarith,hu⟩
  have hh := dial_bound h ht (by unfold Duration.B; positivity) hr 0
  have hp : 1 ≤ expansion o θ t := one_le_two.trans (hT.trans hl)
  rw [dial,zero_add,max_eq_right hp,abs_zero,Duration.B] at hh
  linarith only [hh]

theorem density (h : Tail o C) (ht : o.a ≤ t) :
    |log (o.h t)+log (o.T t)| ≤ 8+4*|C|+3*log (log (o.T t)) := by
  have hv := (h.rough _ ht).density
  rw [Flux.chart_n ht] at hv
  change 1/(8*o.T t*log (o.T t)^3) ≤ (1+|C|)*o.n t at hv
  have ht' := zero_lt_two.trans_le (h.large t ht).1
  have hl := log_ge_one h ht
  have hl' := zero_lt_one.trans_le hl
  have hp := o.hpos ht
  have hd := log_le_log (by positivity) (hv.trans (mul_le_mul_of_nonneg_left (o.n_lt ht).le (by positivity)))
  rw [log_div one_ne_zero (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) ht'.ne',log_one,log_pow,log_mul (by positivity) hp.ne'] at hd
  push_cast at hd
  have he := (h.rough _ ht).energy
  rw [Flux.chart_h ht] at he
  change o.h t ≤ 4*C/o.T t at he
  have hu := log_le_sub_one_of_pos (mul_pos hp ht')
  rw [log_mul hp.ne' ht'.ne'] at hu
  rw [abs_le]
  constructor
  · linarith only [hd,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),log_le_sub_one_of_pos (show 0 < 1+|C| by positivity),abs_nonneg C]
  linarith only [hu,(le_div_iff₀ ht').mp he,le_abs_self C,log_nonneg hl]

end
end Tidal.Summits
