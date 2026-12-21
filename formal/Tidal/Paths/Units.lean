import Tidal.Paths.Dilation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

open Replica
variable {s : Model} {r : Reference} {γ : Route} {u v E : ℝ} {J : Set ℝ}

variable {y z : ℝ} {g : ℝ → ℝ}

variable {p q ρ : ℝ}

theorem dial_top : Tendsto dial (𝓝[>] 0) atTop :=
  tendsto_log_atTop.comp (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)

theorem stretches (hp : 1 ≤ p) (hq : 0 ≤ q) : Tendsto (stretch p q) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [eventually_ge_atTop 0] with z hz
  exact (le_mul_of_one_le_left hz hp).trans (le_add_of_nonneg_right (mul_nonneg hq (sq_nonneg _)))

theorem shrinks (hp : 1 ≤ p) (hq : 0 ≤ q) :
    Tendsto (retarded p q) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_exp_atTop.comp ((stretches hp hq).comp dial_top))),.of_forall fun _ => exp_pos _⟩

theorem dial_eq (p q t : ℝ) : dial (retarded p q t) = stretch p q (dial t) := by
  simp [dial,retarded]

theorem changes (hc : 0 < c) (hf : Tendsto f atTop (𝓝[>] 0)) :
    Tendsto (fun t => Records.proper f c t / dial (f t)) atTop (𝓝 1) := by
  have ht : Tendsto (fun t => -log (f t)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hf)
  have he := (ht.const_div_atTop (log c)).add_const 1
  rw [zero_add] at he
  have hi := (he.log one_ne_zero).div_atTop (dial_top.comp hf)
  have hu := hi.add_const 1
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop (max 1 (-log c))),
    hf.eventually self_mem_nhdsWithin] with t hh ht'
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hh
  have hd : 0 < dial (f t) := log_pos ha
  have hp : 0 < log c + -log (f t) := by linarith only [hb]
  change log (log c/(-log (f t))+1)/dial (f t)+1 = _
  have hz := zero_lt_one.trans ha
  rw [show log c / -log (f t) + 1 = (log c + -log (f t))/(-log (f t)) by
    rw [add_div,div_self hz.ne'],log_div hp.ne' hz.ne',Records.proper,
    log_div hc.ne' (show 0 < f t from ht').ne',sub_eq_add_neg (log c)]
  change (log _-dial (f t))/dial (f t) + _ = _
  rw [sub_div,div_self hd.ne',sub_add_cancel]

end
end Tidal.Paths
