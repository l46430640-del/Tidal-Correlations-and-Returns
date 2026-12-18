import Tidal.Duration.Uniform
import Tidal.Timing.Counts

open Set Filter Topology Real
namespace Tidal.Duration
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

/-! The low-end truncation is immaterial for every cutoff above e.
It lets a change of units act on all readings, including event zero. -/

open Timing Watch Crossover

def dial (c y : ℝ) := log (max 1 (c+y))

theorem increasing (c : ℝ) : Monotone (dial c) :=
  fun _ _ h => log_le_log (zero_lt_one.trans_le (le_max_left ..))
    (max_le_max le_rfl (add_le_add le_rfl h))

theorem reading_lt {c y L : ℝ} (hL : 1 < log L) :
    dial c y < sL L ↔ c+y < log L := by
  rw [dial,sL,log_lt_log_iff (zero_lt_one.trans_le (le_max_left ..))
    (zero_lt_one.trans hL),max_lt_iff,and_iff_right hL]

def Range (K T y : ℝ) := T/4 ≤ y ∧ y ≤ K*T*log T^3

variable {o : Orbit} {t C K D M x : ℝ}

theorem dial_bound (h : Tail o C) (ht : o.a ≤ t) {y : ℝ}
    (hk : 0 < K) (hy : Range K (o.T t) y) (c : ℝ) :
    |dial c y-log (o.T t)| ≤ 4*(1+|c|)+K+3*log (log (o.T t)) := by
  have he := log_ge_one h ht
  have hl := log_nonneg he
  have hh := one_le_two.trans (h.large _ ht).1
  have hu := zero_lt_one.trans_le hh
  have hd := zero_lt_one.trans_le he
  have hg := le_max_left 1 (c+y)
  have hb := le_max_right 1 (c+y)
  have hw := zero_lt_one.trans_le hg
  have h1 : o.T t ≤ 4*(1+|c|)*max 1 (c+y) := by
    linarith only [hy.1,hb,neg_le_abs c,le_mul_of_one_le_right (abs_nonneg c) hg]
  have h2 : max 1 (c+y) ≤ (1+|c|+K)*o.T t*log (o.T t)^3 := by
    have hv := one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ he (n := 3))
    apply max_le
    · rw [mul_assoc]
      exact one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg c]) hv
    linarith only [hy.2,le_abs_self c,hv,le_mul_of_one_le_right (abs_nonneg c) hv]
  have ha := log_le_log hu h1
  have hz := log_le_log hw h2
  rw [log_mul (by positivity) hw.ne'] at ha
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) hu.ne',log_pow] at hz
  push_cast at hz
  have h3 := log_le_sub_one_of_pos (by positivity : 0 < 4*(1+|c|))
  have h4 := log_le_sub_one_of_pos (by positivity : 0 < 1+|c|+K)
  unfold dial
  rw [abs_le]
  constructor <;> linarith only [ha,hz,h3,h4,abs_nonneg c,hk,hl]

def overhead (A C K M c : ℝ) := 250+14*|log A|+24*|C|+K+6*|M|+4*|c|

theorem overhead_pos (A C M c : ℝ) (hk : 0 < K) : 0 < overhead A C K M c := by
  unfold overhead
  positivity

theorem at_event (h : Tail o C) (ht : o.a ≤ t) (hm : 0 ≤ M) (hx : Calm M x)
    {y A : ℝ} (hk : 0 < K) (hy : Range K (o.T t) y) (c : ℝ)
    (k : ℕ) (hf : |log (o.h t)+time x k| ≤ 2*|log A|+34) :
    |dial c y-time x k| ≤ (2*overhead A C K M c+6)*log (size k) := by
  have he := log_ge_one h ht
  have hh := one_le_two.trans (h.large _ ht).1
  have hu := zero_lt_one.trans_le hh
  have hd := zero_lt_one.trans_le he
  have hp := o.hpos ht
  have hg := (h.rough _ ht).energy
  rw [Flux.chart_h ht] at hg
  have hl := log_le_sub_one_of_pos (mul_pos hp hu)
  rw [log_mul hp.ne' hu.ne'] at hl
  have hz := (h.rough _ ht).density.trans
    (mul_le_mul_of_nonneg_left (State.n_le _) (by positivity))
  rw [Flux.chart_h ht] at hz
  change 1/(8*o.T t*log (o.T t)^3) ≤ (1+|C|)*o.h t at hz
  have ha := log_le_log (by positivity) hz
  rw [log_div one_ne_zero (by positivity),log_one,log_mul (by positivity) (by positivity),
    log_mul (by norm_num) hu.ne',log_pow,log_mul (by positivity) hp.ne'] at ha
  have hc := log_le_sub_one_of_pos (show 0 < 1+|C| by positivity)
  push_cast at ha
  obtain ⟨hf1,hf2⟩ := abs_le.mp hf
  let E := 2*|log A|+4*|C|+34
  have hb : 0 < E := by unfold E; positivity
  have ht' : log (o.T t) ≤ time x k + E := by
    unfold E
    linarith only [hf1,hl,(le_div_iff₀ hu).mp hg,le_abs_self C]
  have hm' : log (o.T t) ≤ (M+E)*size k := by
    rw [add_mul]
    exact ht'.trans (add_le_add (time_bound hm hx k) (le_mul_of_one_le_right hb.le
        (one_le_two.trans (size_le k))))
  have hv := log_le_log hd hm'
  rw [log_mul (by positivity) (size_pos k).ne'] at hv
  have hw : log (M+E) ≤ (M+E)/2 := by
    have hw := log_le_sub_one_of_pos (show 0 < (M+E)/2 by positivity)
    rw [log_div (by positivity) two_ne_zero] at hw
    linarith only [hw,log_le_sub_one_of_pos two_pos]
  obtain ⟨h1,h2⟩ := abs_le.mp (dial_bound h ht hk hy c)
  refine le_trans ?_ (absorb (overhead_pos A C M c hk).le k)
  unfold overhead
  unfold E at hv hw ht'
  rw [abs_le]
  constructor <;> linarith only [ha,hc,ht',h1,h2,hv,hw,hf2,log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<8),abs_nonneg (log A),abs_nonneg C,le_abs_self M,abs_nonneg M,log_size_pos k]

end
end Tidal.Duration
