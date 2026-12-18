import Tidal.Spelling.Concatenate

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Fresh (spell)
open scoped ENNReal Classical

/-- The exponential cost of prescribing one more one, with no
restriction on the number or placement of zeros. -/
def rate := sSup {r : ℝ | ∃ n : ℕ, 0 < n ∧ (cost n-log 384)/n = r}

theorem empty : peak 0 = 1 := by
  refine le_antisymm (peak_le 0) ?_
  have h := below (tally_true 0)
  simpa [mass,spell] using h

private theorem multiple (n k : ℕ) :
    cost (n*k) ∈ Icc (k*(cost n-log 384)) (k*(cost n+log 48)) := by
  induction k with
  | zero => simp [cost,empty]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.cast_succ]
    obtain ⟨ha,hb⟩ := cost_add (n*k) n
    constructor <;> linarith only [ha,hb,ih.1,ih.2]

private theorem interval (k : ℕ) (hk : 0 < k) :
    rate ∈ Icc ((cost k-log 384)/k) ((cost k+log 48)/k) := by
  let A := {r : ℝ | ∃ n : ℕ, 0 < n ∧ (cost n-log 384)/n = r}
  have hm : (cost k-log 384)/k ∈ A := ⟨k,hk,rfl⟩
  have hu : ∀ r ∈ A, r ≤ (cost k+log 48)/k := by
    rintro _ ⟨n,hn,rfl⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm,mul_comm _ (n:ℝ)]
    exact (multiple n k).1.trans ((congrArg cost (Nat.mul_comm n k)).trans_le (multiple k n).2)
  exact ⟨le_csSup ⟨_,hu⟩ hm,csSup_le ⟨_,hm⟩ hu⟩

theorem finite_error (k : ℕ) :
    cost k ∈ Icc (rate*k-log 48) (rate*k+log 384) := by
  by_cases hk : k = 0
  · rw [hk,cost,empty,log_one,Nat.cast_zero,mul_zero]
    constructor <;> linarith [log_pos (by norm_num : (1:ℝ) < 48),
      log_pos (by norm_num : (1:ℝ) < 384)]
  have hp : 0 < (k:ℝ) := by positivity
  obtain ⟨hl,hu⟩ := interval k (Nat.pos_of_ne_zero hk)
  constructor <;> linarith only [(div_le_iff₀ hp).mp hl,(le_div_iff₀ hp).mp hu]

theorem exponential (k : ℕ) :
    peak k ∈ Icc (exp (-rate*k)/384) (48*exp (-rate*k)) := by
  obtain ⟨hl,hu⟩ := finite_error k
  unfold cost at hl hu
  have hp := peak_pos k
  rw [mem_Icc,← log_le_log_iff (by positivity) hp,← log_le_log_iff hp (by positivity),
    log_mul (by norm_num) (by positivity),log_div (by positivity) (by norm_num),log_exp]
  constructor <;> linarith

theorem limit : Tendsto (fun k : ℕ => -log (peak k)/(k:ℝ)) atTop (𝓝 rate) := by
  have hh (c : ℝ) : Tendsto (fun k : ℕ => rate+c/(k:ℝ)) atTop (𝓝 rate) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat c).const_add rate
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hh (-log 48)) (hh (log 384))
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hp : 0 < (k:ℝ) := by positivity
    rw [le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',← sub_eq_add_neg]
    exact (finite_error k).1
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hp : 0 < (k:ℝ) := by positivity
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  exact (finite_error k).2

theorem rate_bounds : rate ∈ Icc (2*log (20/13)) (2*log (5/3)) := by
  have hh (b c : ℝ) : Tendsto (fun k : ℕ => b+c/(k:ℝ)) atTop (𝓝 b) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat c).const_add b
  constructor
  · apply le_of_tendsto_of_tendsto (hh _ (-log 4)) limit
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hp : 0 < (k:ℝ) := by positivity
    rw [le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',← sub_eq_add_neg,mul_comm]
    exact (cost_bounds k).1
  apply le_of_tendsto_of_tendsto limit (hh _ (log 4))
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hp : 0 < (k:ℝ) := by positivity
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',mul_comm]
  exact (cost_bounds k).2

theorem rate_pos : 0 < rate := (mul_pos two_pos (log_pos (by norm_num))).trans_le rate_bounds.1

end
end Tidal.Spelling
