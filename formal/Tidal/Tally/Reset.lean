import Tidal.Tally.Direct

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tally
noncomputable section
open scoped NNReal

open Real Timing Shadow
open scoped Classical
variable {C x K M t θ z : ℝ} {J : ℕ → ℕ} {i k : ℕ}

open BianchiIX Entropy Crossover Watch
variable {S : Set ℝ} {ε D y : ℝ} {n : ℕ}

variable {A : ℝ → ℝ} {N : ℝ → ℕ} {F : ℕ → ℕ}

theorem Estimate.top (he : Estimate x A N) (ha : Tendsto A atTop atTop) :
    Tendsto N atTop atTop := by
  obtain ⟨D,_,hD⟩ := he 1 one_pos
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [hD,ha.eventually (eventually_gt_atTop
    (time x 0+(h+1)*k+D*log (size 0)))] with L hL ht
  have hv := (abs_le.mp (hL 0)).2
  rw [Nat.cast_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg _)] at hv
  by_contra! hl
  have hu := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hl : (N L:ℝ) < k)
    (by linarith [hpos] : 0 < h+1)
  linarith only [hu,hv,ht]

theorem rebased (hx : Point x) (hf : F = Entropy.digit x) (he : Estimate x A N)
    (ha : Tendsto A atTop atTop) (k : ℕ) (hp : 0 < ε) :
    ∃ D ≥ 0, ∀ᶠ L in atTop, ∀ i : ℕ, ∃ ξ, |ξ-h| ≤ ε ∧
      |A L-clock (fun j => F (k+j)) i-ξ*(((N L-k:ℕ):ℝ)-i)| ≤ D*log (size i) := by
  subst F
  obtain ⟨D,hd,hD⟩ := he.slope hp
  let B := D*log (size k)+|time x k|+4*log 2
  have hl := log_two_pos
  have hb : 0 ≤ B := by have := log_size_pos k; unfold B; positivity
  refine ⟨D+B/log 2,by positivity,?_⟩
  filter_upwards [hD,(he.top ha).eventually (eventually_ge_atTop k)] with L hL hn i
  obtain ⟨ξ,hξ,hh⟩ := hL (k+i)
  refine ⟨ξ,hξ,?_⟩
  rw [Nat.cast_sub hn,sub_sub (N L:ℝ),← Nat.cast_add]
  have hb' := mul_le_mul_of_nonneg_left (two i) (show 0 ≤ B/log 2 by positivity)
  rw [div_mul_cancel₀ _ hl.ne'] at hb'
  have ht := interval hx k i
  unfold B at *
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hh).1,
    (abs_le.mp hh).2,hb',le_abs_self (time x k),neg_le_abs (time x k),
    mul_le_mul_of_nonneg_left (subadd k i) hd]

theorem locate (hx : Point x) (hf : F = Entropy.digit x) (he : Estimate x A N)
    (ha : Tendsto A atTop atTop) (k : ℕ) :
    ∃ D ≥ 0, ∀ᶠ L in atTop, ∀ i : ℕ, A L = clock (fun j => F (k+j)) i →
      |(((N L-k:ℕ):ℝ)-i)| ≤ D*log (size i) := by
  obtain ⟨D,hd,hD⟩ := rebased hx hf he ha k (half_pos hpos)
  have hv := half_pos hpos
  refine ⟨D/(h/2),by positivity,?_⟩
  filter_upwards [hD] with L hL i hi
  obtain ⟨ξ,hξ,hh⟩ := hL i
  have hp : h/2 ≤ ξ := by linarith only [(abs_le.mp hξ).1]
  rw [hi,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos (hv.trans_le hp)] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hv,mul_comm]
  exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans hh

theorem level (hx : Point x) (hf : F = Entropy.digit x) (he : Estimate x sL N) (k : ℕ) :
    ∃ D ≥ 0, ∀ᶠ i in atTop,
      let L := exp ((pair (fun j => F (k+j)) i).1^2)
      |(((N L-k:ℕ):ℝ)-i)| ≤ D*log (size i) := by
  obtain ⟨D,hd,hD⟩ := locate hx hf he Timing.scale_top k
  subst F
  let q := fun i => (pair (fun j => Entropy.digit x (k+j)) i).1
  have hc : ∀ i, sL (exp (q i^2)) = clock (fun j => Entropy.digit x (k+j)) i := by
    intro i
    simp only [sL,log_exp,log_pow,Nat.cast_ofNat,clock,q]
  have ht : Tendsto (fun i => sL (exp (q i^2))) atTop atTop := by
    simp_rw [hc,offset hx]
    have hu := Q_growth (gaussMap^[k] x)
    have hv : Tendsto (Q (gaussMap^[k] x)) atTop atTop := by
      refine (Q_mono _).tendsto_atTop_atTop fun b => ?_
      obtain ⟨i,hi⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
        |>.eventually (eventually_ge_atTop b)).exists
      exact ⟨_,hi.trans ((le_mul_of_one_le_right (by positivity) (Q_lower _ 0)).trans (hu 0 i))⟩
    exact (tendsto_log_atTop.comp hv).const_mul_atTop two_pos
  have hh : Tendsto (fun i => exp (q i^2)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ht
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with i hi
    simp only [sL,log_exp] at hi ⊢
    have hn : q i^2 ≠ 0 := by intro hz; simp [hz] at hi; linarith
    exact (log_le_sub_one_of_pos ((sq_nonneg _).lt_of_ne hn.symm : 0 < q i^2)).trans
      (by linarith only [add_one_le_exp (q i^2)])
  exact ⟨D,hd,(hh.eventually hD).mono fun i hi => hi i (hc i)⟩

end
end Tidal.Tally
