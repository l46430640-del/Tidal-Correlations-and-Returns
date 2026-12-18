import Tidal.Subsequence.Domination
import Tidal.Subsequence.Mean

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Mixing Fluctuation
open Deviation (Pair bit mbit invariant median)
open scoped ENNReal Classical

theorem score_average (n : ℕ) :
    (∫ p, score n n p * (9:ℝ)^(n+n) ∂invariant) ≤ 5 := by
  rw [integral_mul_const,total_mass (valid n n)]
  obtain ⟨hh,hg⟩ := budget n n
  refine (mul_le_mul_of_nonneg_right (add_le_add hh hg)
    (by positivity : 0 ≤ (9:ℝ)^(n+n))).trans_eq ?_
  rw [show ∀ a : ℝ, 4*a+a = 5*a by intro a; ring,mul_assoc,← mul_pow]
  norm_num

theorem scaled (n : ℕ) (p : Pair) :
    (54:ℝ)^(longest n p) / 36^n ≤ score n n p*9^(n+n) := by
  obtain ⟨f,g,hf,hg,he⟩ := optimal n p
  rw [div_le_iff₀ (by positivity)]
  refine (dominate n n hf hg he).trans_eq ?_
  rw [← two_mul,pow_mul,pow_mul,mul_assoc,← mul_pow]
  norm_num

theorem moment_bound (n : ℕ) :
    (∫ p, (54:ℝ)^(longest n p) ∂invariant) ≤ 5*(36:ℝ)^n := by
  rw [← div_le_iff₀ (by positivity),← integral_div]
  exact (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    ((valid n n).integrable.mul_const _) (.of_forall (scaled n))).trans (score_average n)

theorem tangent (n : ℕ) (p : Pair) :
    log (3/2)*n-log 54*cost n p+1 ≤ score n n p*(9:ℝ)^(n+n) := by
  apply (add_one_le_exp _).trans
  have ha : log (3/2)*n-log 54*cost n p =
      longest n p*log 54 - n*log 36 := by
    rw [cost_eq,show (3/2:ℝ) = 54/36 by norm_num,log_div (by norm_num) (by norm_num)]
    ring
  rw [ha,exp_sub,exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)]
  exact scaled n p

theorem minimum (n : ℕ) : log (3/2)*n ≤ log 54*expected n + 4 := by
  have hu := (integrable_cost n).const_mul (log 54)
  have hi := (integrable_const (log (3/2)*n)).sub hu
  have hv := (integral_mono (hi.add (integrable_const 1))
    ((valid n n).integrable.mul_const _) (tangent n)).trans (score_average n)
  rw [integral_add' hi (integrable_const _), integral_sub' (integrable_const _) hu,
    integral_const,integral_const,probReal_univ,one_smul,one_smul,integral_const_mul] at hv
  unfold expected
  linarith only [hv]

theorem lower : log (3/2)/log 54 ≤ price := by
  have hs : Tendsto (fun n : ℕ => (log 54*expected n+4)/n) atTop (𝓝 (log 54*price)) := by
    simpa only [add_div,mul_div_assoc,add_zero] using (converges.const_mul (log 54)).add
      (tendsto_const_nhds (x := (4:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  rw [div_le_iff₀ (log_pos (by norm_num)),mul_comm]
  apply ge_of_tendsto hs
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (le_div_iff₀ (by positivity)).mpr (minimum n)

theorem one_tenth : 1/10 < price := by
  apply lt_of_lt_of_le _ lower
  have h := log_lt_log (by norm_num : (0:ℝ) < 54)
    (by norm_num : (54:ℝ) < (3/2)^10)
  rw [log_pow] at h
  rw [lt_div_iff₀ (log_pos (by norm_num))]
  linarith

end
end Tidal.Subsequence
