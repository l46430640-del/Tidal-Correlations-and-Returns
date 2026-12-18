import Tidal.Alternation.Sighting

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Deviation Crossover
open Spelling (peak rate rate_pos)
open scoped Classical ENNReal

variable {b : ℕ → Bool}

theorem Times.grow (h : Times b) : Tendsto (longest b) atTop atTop := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  apply tendsto_atTop.mpr
  intro j
  let i := max j k
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*exp (rate*i)*i^2))] with N hN
  exact (le_max_left ..).trans (((hk i (le_max_right ..) N).2 hN).le)

theorem Times.error (h : Times b) :
    ∀ᶠ N in atTop, let k := longest b N
      |log N-rate*k| ≤ 2*log k + (rate+4*log 2) := by
  have ht := h.grow
  filter_upwards [eventually_gt_atTop 0,ht.eventually h,(tendsto_atTop_mono
    (fun N => Nat.le_succ (longest b N)) ht).eventually h,ht.eventually (eventually_gt_atTop 0)]
    with N hN h₁ h₂ hk
  let k := longest b N
  have hp : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  have hn : 0 < (k:ℝ) := by linarith
  have hl := log_lt_log (by positivity) ((h₁ N).1 (witnessed b N))
  change log (exp (rate*k)/k^2) < log N at hl
  rw [log_div (by positivity) (by positivity),log_exp,log_pow,Nat.cast_ofNat] at hl
  have hu : (N:ℝ) < 4*exp (rate*((k+1:ℕ):ℝ))*((k+1:ℕ):ℝ)^2 := by
    by_contra! he
    exact (Nat.not_succ_le_self k) (((h₂ N).2 he).le)
  have hq := log_lt_log (by positivity) hu
  push_cast at hq
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_exp,log_pow,Nat.cast_ofNat,show (4:ℝ)=2^2 by norm_num,log_pow,Nat.cast_ofNat] at hq
  have hx := log_le_log (by positivity) (show (k:ℝ)+1 ≤ 2*k by linarith)
  rw [log_mul two_ne_zero hn.ne'] at hx
  change |log N-rate*k| ≤ 2*log k + (rate+4*log 2)
  rw [abs_le]
  constructor <;> linarith only [hl,hq,hx,rate_pos,log_two_pos]

theorem Times.measure (h : Times b) :
    Tendsto (fun N : ℕ => log N/longest b N) atTop (𝓝 rate) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp h.grow
  have hz := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul 2
  have hv := hz.add (ht.const_div_atTop (rate+4*log 2))
  rw [mul_zero,add_zero] at hv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [h.error,h.grow.eventually (eventually_gt_atTop 0)] with N hh hn
  have hn' : 0 < (longest b N:ℝ) := by positivity
  change ‖log N/longest b N-rate‖ ≤
    2*(log (longest b N)/longest b N) + (rate+4*log 2)/longest b N
  rw [Real.norm_eq_abs,div_sub' hn'.ne',mul_comm _ rate,abs_div,abs_of_pos hn',
    ← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right hn']
  exact hh

def Record (b : ℕ → Bool) : Prop :=
  Times b ∧ Tendsto (fun N : ℕ => log N/longest b N) atTop (𝓝 rate)

theorem typical : ∀ᵐ x ∂phase, Record (Letter.bits x) := times.mono fun _ h => ⟨h,h.measure⟩

end
end Tidal.Alternation
