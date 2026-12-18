import Tidal.Timing.Inverse
import Tidal.Watch.Ahead

open Set Filter Topology Real
namespace Tidal.Timing
noncomputable section
open BianchiIX MeasureTheory Turn Shadow Selection Entropy Watch
open scoped ENNReal Classical

/-! Exponential accuracy in area time is doubly exponential in era number.
The time at the preceding transition suffices. -/

variable {a : Train} {x C b : ℝ} {j : ℕ → ℕ} {S : Set ℝ}

def precision (b : ℝ) (i : ℕ) := exp (-exp (b*(i+1:ℝ)))

theorem precision_pos (b : ℝ) (i : ℕ) : 0 < precision b i := exp_pos _

theorem Chain.rate (hc : Chain a x j C) (hr : Watch.Regular S) (hx : x ∈ S) :
    Tendsto (fun k : ℕ => reading a j k/k) atTop (𝓝 h) := by
  obtain ⟨_,hm,hu⟩ := hr.increment
  exact Timing.limit (Z := fun _ => x) (A := reading a j) hr (.of_forall fun _ => hx)
    tendsto_id (.of_forall (hc.close hm (hu x hx)))

theorem Chain.precise (hc : Chain a x j C) (hr : Watch.Regular S) (hx : x ∈ S)
    (hb : 0 < b) (hl : b < h) {f : ℕ → ℝ}
    (hf : ∃ c > 0, ∀ᶠ k in atTop, |f k| ≤ exp (-(c*a.T (j k-1)))) :
    ∀ᶠ k in atTop, |f k| ≤ precision b k/10 := by
  obtain ⟨c,hp,he⟩ := hf
  obtain ⟨v,hv,hu⟩ := exists_between hl
  have hi := hc.rate hr hx
  have hu' := (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hv)).eventually
    (eventually_ge_atTop (log (2/c)+2*b))
  have ht := (tendsto_natCast_atTop_atTop.const_mul_atTop hb).eventually
    (eventually_ge_atTop (log 10))
  rw [← map_add_atTop_eq_nat 1,Filter.eventually_map]
  filter_upwards [hi.eventually (lt_mem_nhds hu),hu',ht,eventually_gt_atTop 0,
    (tendsto_add_atTop_nat 1).eventually he] with k hk hm ht' hk' hf'
  have ha := (lt_div_iff₀ (by positivity : 0 < (k:ℝ))).mp hk
  have hz : j k < j (k+1) := hc.increasing (Nat.lt_succ_self k)
  have hd := a.time_mono.monotone (show j k ≤ j (k+1)-1 by omega)
  have h1 : exp (log (2/c)+b*((k:ℝ)+1+1)) ≤ exp (reading a j k) :=
    exp_le_exp.mpr (by linarith)
  rw [exp_add,exp_log (by positivity),reading,exp_log (zero_lt_one.trans (hc.time_gt _))] at h1
  have ht'' : log 10 ≤ exp (b*((k:ℝ)+1+1)) := by
    linarith only [ht',hb,add_one_le_exp (b*((k:ℝ)+1+1))]
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at h1
  refine hf'.trans ?_
  simp only [precision,Nat.cast_succ]
  rw [← exp_log (show (0:ℝ)<10 by norm_num),← exp_sub]
  apply exp_le_exp.mpr
  linarith only [h1,mul_le_mul_of_nonneg_right hd hp.le,ht'']

theorem smaller (hb : 0 < b) :
    Tendsto (fun i : ℕ => precision b i/(1/10^(i+1))) atTop (𝓝 0) := by
  have hu := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp decimal_precision.top)
  apply squeeze_zero' (Eventually.of_forall fun i => div_nonneg (precision_pos ..).le
    (by positivity)) _ hu
  filter_upwards [((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually
    (dominates hb 1 (2*log 10)))] with i hi
  simp only [precision,Function.comp_apply,← decimal_radius,← exp_sub,exp_le_exp,decimal]
  rw [pow_one] at hi
  linarith

end
end Tidal.Timing
