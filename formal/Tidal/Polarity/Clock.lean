import Tidal.Polarity.Threshold
import Tidal.Timing.Stream

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}
open Shadow Timing
variable {a : Train} {J : ℕ → ℕ} {C t u v : ℝ} {m : ℕ}

/-- An unmodified sample index includes exactly the passages strictly before s. -/
abbrev stopAt (w : Stream J) (s : ℝ) := Timing.index w.passage s

theorem around (w : Stream J) (he : Tendsto w.era atTop atTop) {s : ℝ} (hs : w.era 0 < s) :
    J (w.complete s)+1 ≤ stopAt w s ∧ stopAt w s ≤ J (w.complete s+1)+1 := by
  have hl := (w.left (w.complete s)).trans_lt (before (f := w.era) (s := s)
    (by change _ < w.observed s; rw [w.entered he hs]; omega))
  refine ⟨(index_iff w.pulses (w.passage_top he)).mpr hl,?_⟩
  exact Nat.sInf_le (show s ≤ w.passage (J (w.complete s+1)+1) from
    (le_trans (show s ≤ w.era (w.complete s+1) by
      rw [← w.entered he hs]; exact reached he _) (w.right _)))

theorem change_scale {f : ℕ → ℝ} {N : ℝ → ℕ} {d : ℝ} (hn : Trim.Rate N)
    (hf : Tendsto (fun n => f n / n) atTop (𝓝 d)) :
    Tendsto (fun s => f (N s) / s) atTop (𝓝 (d * (1/h))) := by
  apply ((hf.comp hn.top).mul hn).congr'
  filter_upwards [hn.top.eventually (eventually_gt_atTop 0)] with s hs
  exact div_mul_div_cancel₀ (by positivity : (N s:ℝ) ≠ 0)

theorem clock {f : ℕ → ℝ} {d : ℝ} {w : Stream J} (hn : Trim.Rate w.complete)
    (he : Tendsto w.era atTop atTop) (hm : Monotone f)
    (hf : Tendsto (fun n => f (J n+1) / n) atTop (𝓝 d)) :
    Tendsto (fun s => f (stopAt w s) / s) atTop (𝓝 (d * (1/h))) := by
  have hl := change_scale (f := fun n => f (J n+1)) hn hf
  have hu := change_scale (f := fun n => f (J n+1)) hn.succ hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (w.era 0),eventually_gt_atTop 0] with s hs hp
    exact div_le_div_of_nonneg_right (hm (around w he hs).1) hp.le
  filter_upwards [eventually_gt_atTop (w.era 0),eventually_gt_atTop 0] with s hs hp
  exact div_le_div_of_nonneg_right (hm (around w he hs).2) hp.le

theorem monotone (b c : Bool) (r : ℕ → ℝ) (u : ℝ) : Monotone (count b c r u) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [count,count,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (by unfold mark; split <;> norm_num)

def half (u : ℝ) := 3*log u/π^2

theorem ideal_clock (hc : Chain a x J C) (hx : Typical x) (b c : Bool)
    {w : Stream J} (hn : Trim.Rate w.complete) (he : Tendsto w.era atTop atTop)
    (hu : 1 ≤ u) :
    Tendsto (fun s => count b c (q a.r) u (stopAt w s)/s) atTop (𝓝 (half u)) := by
  have hh := clock hn he (monotone b c (q a.r) u) (threshold hc hx b c hu)
  have hp : log u/(2*log 2)*(1/h) = half u := by
    have := log_two_pos
    unfold half h
    field_simp
    ring
  rwa [hp] at hh

end
end Tidal.Polarity
