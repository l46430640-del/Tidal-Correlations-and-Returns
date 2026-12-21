import Tidal.Tally.Inverse

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tally
noncomputable section
open scoped NNReal

open Real Timing Shadow
open scoped Classical
variable {C x K M t θ z : ℝ} {J : ℕ → ℕ} {i k : ℕ}

open BianchiIX Entropy Crossover Watch
variable {S : Set ℝ} {ε D y : ℝ} {n : ℕ}

def Estimate (x : ℝ) (A : ℝ → ℝ) (N : ℝ → ℕ) : Prop :=
  ∀ ε > 0, ∃ D ≥ 0, ∀ᶠ L in atTop, ∀ i : ℕ,
    |A L-time x i-h*((N L:ℝ)-i)| ≤ ε*|(N L:ℝ)-i|+D*log (size i)

variable {A : ℝ → ℝ} {N : ℝ → ℕ}

theorem Estimate.slope (he : Estimate x A N) (hp : 0 < ε) :
    ∃ D ≥ 0, ∀ᶠ L in atTop, ∀ i : ℕ,
      ∃ ξ, |ξ-h| ≤ ε ∧ |A L-time x i-ξ*((N L:ℝ)-i)| ≤ D*log (size i) := by
  obtain ⟨D,hd,hD⟩ := he ε hp
  refine ⟨D,hd,?_⟩
  filter_upwards [hD] with L hL i
  exact clamp hp (mul_nonneg hd (log_size_pos i).le) (hL i)

theorem Estimate.limit (he : Estimate x A N)
    {ι : Type*} {l : Filter ι} {L : ι → ℝ} {a : ι → ℕ} (hl : Tendsto L l atTop)
    (hd : ∀ᶠ i in l, N (L i) ≠ a i)
    (ha : Tendsto (fun i => log (size (a i))/|(N (L i):ℝ)-a i|) l (𝓝 0)) :
    Tendsto (fun i => (A (L i)-time x (a i))/((N (L i):ℝ)-a i)) l (𝓝 h) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  obtain ⟨D,_,hD⟩ := he _ (half_pos hp)
  have ht := ha.const_mul D
  rw [mul_zero] at ht
  filter_upwards [hl.eventually hD,ht.eventually_lt_const (half_pos hp),hd] with i hx hh hi
  have hn : (N (L i):ℝ)-a i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi)
  rw [Real.dist_eq,div_sub' hn,mul_comm _ h,abs_div,div_lt_iff₀ (abs_pos.mpr hn)]
  rw [← mul_div_assoc,div_lt_iff₀ (abs_pos.mpr hn)] at hh
  linarith only [hx (a i),hh]

theorem estimate (w : Stream J) (hr : Watch.Regular S) (hx : x ∈ S)
    (hk : 0 ≤ K) (hc : Close K x w.era)
    (ha : Tendsto A atTop atTop) (hs : ∀ᶠ L in atTop, N L = w.observed (A L)) :
    Estimate x A N := by
  intro ε he
  obtain ⟨D,hd,hD⟩ := uniform hr hk he
  have ht := w.era_top hr hx hc
  refine ⟨D,hd,?_⟩
  filter_upwards [ha.eventually (eventually_gt_atTop (w.era 0)),hs] with L hL hn i
  rw [hn,w.entered ht hL]
  exact hD x hx _ _ (w.stop ht hc hL) i

end
end Tidal.Tally
