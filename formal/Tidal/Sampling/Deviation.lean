import Tidal.Sampling.Mean
import Tidal.Deviation.Trial

open Set Filter Topology Real
namespace Tidal.Sampling
noncomputable section
open BianchiIX Entropy Deviation MeasureTheory
open scoped Classical ENNReal

open Fluctuation

variable {k l n N : ℕ}

def slack (N : ℕ) := 1/(log N+1)^2

def bad (N k l : ℕ) := deviates (score N (max k l) k l) (slack N)

theorem small_log :
    ∀ᶠ n : ℕ in atTop, 1000000*log ((n:ℝ)+1)^4 ≤ n := by
  have hh := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 4 one_ne_zero).comp
    (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)
  filter_upwards [hh.eventually_le_const (by norm_num : (0:ℝ) < 1/1000000),
    eventually_gt_atTop (0:ℕ)] with n hn hp
  simp only [Function.comp_apply,one_mul,add_neg_cancel_right] at hn
  linarith only [(div_le_iff₀ (show (0:ℝ) < n by positivity)).mp hn]

theorem exponent :
    ∀ᶠ n : ℕ in atTop, ∀ N, n^2 ≤ N → N < (n+1)^2 →
      8*exp (2 - (min (slack N) 1)^2*((2*N:ℕ):ℝ)/800) ≤ exp (-7*n) := by
  filter_upwards [small_log,eventually_ge_atTop (8:ℕ),
    (tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop 1)] with n hn hp hl N hN hN'
  have ha : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hb : (1:ℝ) ≤ N := by exact_mod_cast ha
  have hc := log_nonneg hb
  have hu : log N + 1 ≤ 3*log ((n:ℝ)+1) := by
    have ht := log_le_log (by positivity : (0:ℝ) < N)
      (show (N:ℝ) ≤ ((n:ℝ)+1)^2 by exact_mod_cast hN'.le)
    rw [log_pow] at ht
    norm_num at ht
    change 1 ≤ log ((n:ℝ)+1) at hl
    linarith only [hl,ht]
  have hd : 4000*(log N+1)^4 ≤ n := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 4)
      (by norm_num)) ?_
    nlinarith only [hn,show 0 ≤ log ((n:ℝ)+1)^4 from by positivity]
  have he : 10*(n:ℝ) ≤ (min (slack N) 1)^2*((2*N:ℕ):ℝ)/800 := by
    rw [slack,min_eq_left (by rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))]
    push_cast
    field_simp
    have ht := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)
    nlinarith only [ht,show (n:ℝ)^2 ≤ N by exact_mod_cast hN]
  rw [← exp_log (by norm_num : (0:ℝ)<8),← exp_add,exp_le_exp]
  linarith only [he,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
    show (8:ℝ) ≤ n by exact_mod_cast hp]

/-- Test all sample sizes between consecutive squares. The tail is
exponential in the smaller square root, as required by the transfer to
perturbations of a common base point. -/
def tests (n : ℕ) := ((Finset.range ((n+1)^2)) ×ˢ (Finset.range ((n+1)^2)) ×ˢ
    Finset.range ((n+1)^2)).filter fun a : ℕ × ℕ × ℕ =>
  n^2 ≤ a.1 ∧ 0 < max a.2.1 a.2.2 ∧ max a.2.1 a.2.2 ≤ a.1

def doubtful (n : ℕ) := ⋃ a ∈ tests n, bad a.1 a.2.1 a.2.2

theorem deviation :
    ∀ᶠ n in atTop, area (doubtful n) ≤ ENNReal.ofReal (exp (-(n:ℝ))) := by
  filter_upwards [exponent] with n hn
  have ht (a : ℕ × ℕ × ℕ) (ha : a ∈ tests n) :
      area (bad a.1 a.2.1 a.2.2) ≤ ENNReal.ofReal (exp (-7*n)) := by
    simp only [tests,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at ha
    obtain ⟨⟨hs,_⟩,hb,hp,hk⟩ := ha
    have hm := hp.trans_le hk
    have hd := log_nonneg (show (1:ℝ) ≤ a.1 by exact_mod_cast hm)
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    refine (concentration (δ := slack a.1) (by unfold slack; positivity)
      (by positivity : 0 < 2*a.1) (sensitive (le_max_left ..) (le_max_right ..) hp hk)).trans ?_
    exact hn a.1 hb hs
  have hc : ((tests n).card:ℝ) ≤ ((n:ℝ)+1)^6 := by
    apply Nat.cast_le.mpr (Finset.card_filter_le _ _) |>.trans
    rw [Finset.card_product,Finset.card_product,Finset.card_range]
    push_cast
    exact le_of_eq (by ring)
  apply (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum ht).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (hc.trans (pow_le_pow_left₀
    (by positivity) (add_one_le_exp n) 6)) (exp_pos _).le).trans_eq ?_
  rw [← exp_nat_mul,← exp_add]
  congr 1
  push_cast
  ring

def Checked (n : ℕ) (p : Pair) := p ∉ doubtful n

theorem reliable_tests : ∀ᶠ u in Trial.reliable, Checked u.N u.p := by
  refine ⟨1,one_pos,1,one_pos,?_⟩
  filter_upwards [deviation] with n hn
  exact ⟨_,by simpa using hn,by rintro u rfl _ hu; exact hu⟩

theorem usual : ∀ᵐ p ∂area, ∀ᶠ n in atTop, Checked n p := by
  apply bc (exp_summable one_pos)
  simpa using deviation

end
end Tidal.Sampling
