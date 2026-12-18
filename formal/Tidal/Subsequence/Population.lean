import Tidal.Subsequence.Frequencies
import Tidal.Subsequence.Mean

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Mixing
open Deviation (Pair bit mbit invariant)
open scoped ENNReal Classical

theorem combined (n r : ℕ) :
    ∑ k ∈ Finset.range r, ∑ j ∈ Finset.range (width n), (γ.real (positions n j k))^2 ≤
      n-expected n := by
  let e k j := positions n j k ×ˢ positions n j k
  let w (k j : ℕ) := (e k j).indicator fun _ => (1:ℝ)
  have hm (k j : ℕ) : MeasurableSet (e k j) := (m_seen n j k).prod (m_seen n j k)
  have hi (k j : ℕ) : Integrable (w k j) invariant :=
    (integrable_const _).indicator (hm k j)
  have he (k j : ℕ) : (∫ p, w k j p ∂invariant) = (γ.real (positions n j k))^2 := by
    unfold w
    rw [integral_indicator (hm k j),setIntegral_const]
    simp [e,invariant,measureReal_prod_prod,pow_two]
  have hs (k : ℕ) : Integrable (fun p => ∑ j ∈ Finset.range (width n), w k j p) invariant :=
    integrable_finsetSum _ fun j _ => hi k j
  have hu := integral_mono (integrable_finsetSum (Finset.range r) (fun k _ => hs k))
    ((integrable_const (n:ℝ)).sub (integrable_cost n)) (by
      intro p
      simp only [Pi.sub_apply,cost_eq,sub_sub_cancel]
      change (∑ k ∈ Finset.range r, ∑ j ∈ Finset.range (width n), w k j p) ≤
        (longest n p:ℝ)
      simpa [w,e,positions,indicator] using common n (width n) r p)
  rw [integral_finsetSum _ (fun k _ => hs k), integral_sub' (integrable_const _)
    (integrable_cost n),integral_const,probReal_univ,one_smul] at hu
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j),he] at hu
  exact hu

theorem dual_count (r : ℕ) (w : ℕ → ℝ) :
    ∑ k ∈ Finset.range r, (2*w k*freq k-w k^2*freq 0) ≤ 1-price := by
  have ht := tendsto_finsetSum (Finset.range r) fun k _ =>
    ((hits_lim k).const_mul (2*w k)).sub (width_limit.const_mul (w k^2))
  refine le_of_tendsto_of_tendsto ht (converges.const_sub 1) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (n:ℝ) ≠ 0 := by positivity
  have hl (k : ℕ) : 2*w k*(hits n k/n) - w k^2*(width n/n) ≤
      (∑ j ∈ Finset.range (width n), (γ.real (positions n j k))^2)/n := by
    have hv : (∑ j ∈ Finset.range (width n), (2*w k*γ.real (positions n j k)-w k^2)) ≤
        ∑ j ∈ Finset.range (width n), (γ.real (positions n j k))^2 :=
      Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (γ.real (positions n j k)-w k)]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_comm (width n:ℝ)] at hv
    rw [← mul_div_assoc,← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right hv (Nat.cast_nonneg n)
  refine (Finset.sum_le_sum (fun k (_ : k ∈ Finset.range r) => hl k)).trans ?_
  rw [← Finset.sum_div,← div_self h]
  exact (div_le_div_of_nonneg_right (combined n r) (Nat.cast_nonneg n)).trans_eq
    (sub_div ..)

end
end Tidal.Subsequence
