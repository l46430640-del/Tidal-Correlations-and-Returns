import Tidal.Percentile.Assembly

open Set Filter Topology Real
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover Percentile
open scoped Classical

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

/-- Choose the quantile first. No bound on the number of switches is needed. -/
theorem Aligned.unlabelled (h : N.Aligned w) (l : S) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ η > 0, ∃ n₀ : ℕ, ∀ᶠ ε in 𝓝[N.changes l] 0,
      ∀ n ≥ n₀, ∀ I ∈ keep η n, ∀ c, ∀ (x : Rider (Data.first d)) (y : Rider (Data.second d)),
      ∀ (f : Axes (N.west l x)) (a : Axes (N.series l y ε)), ∀ p q,
      let g := ((N.model c l).world ε).g
      |shared I (raw (f.signal g) p) (raw (a.signal g) q) s -
        (1-Percentile.weight ε n)| < ρ := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < ρ/4 by positivity))] with s hs ht hk
  change 0 < s at hs
  obtain ⟨η,hη,n₀,hh⟩ := h.percentiles l (ρ*s/4) (by positivity)
  refine ⟨η,hη,n₀,?_⟩
  filter_upwards [hh] with ε he n hn I hi c x y f a p q
  exact (he n hn I hi c x y f a).blind.fine p q ⟨hs,le_of_lt ht⟩ (le_of_lt hk) le_rfl

/-- For one mixed list the worst diagonal bias at the median is
attained by choosing the cut from the announced bit alone. -/
theorem Aligned.attains (h : N.Aligned w) (l : S) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ᶠ ε in 𝓝[N.changes l] 0, Percentile.weight ε n = 0 ∧
      ∀ c, ∀ (x : Rider (Data.first d)) (y : Rider (Data.second d)),
      ∀ (f : Axes (N.west l x)) (a : Axes (N.series l y ε)), ∀ e,
      let g := ((N.model c l).world ε).g
      |common (Finset.range n) (raw (f.signal g) (switch (f.signal g))) (height (a.signal g) e)
        (1/2) - low (1/2)| ≤ ρ := by
  obtain ⟨η,hη,n₀,hh⟩ := h.percentiles l ρ hρ
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop 0] with n hn hn'
  have hd := (h.full l).2.1
  filter_upwards [hh,(horizon_top.mono_left (nhdsWithin_mono _ hd)).eventually
    (eventually_ge_atTop (n:ℝ))] with ε he he'
  have hw : Percentile.weight ε n = 0 := by
    rw [weight_eq]
    exact max_eq_right (sub_nonpos.mpr ((one_le_div (by positivity : 0 < (n:ℝ))).mpr he'))
  refine ⟨hw,fun c x y f a e => ?_⟩
  have hi : Finset.range n ∈ keep η n := kept.mpr
    ⟨Finset.Subset.refl _,by rw [Finset.card_range,sub_self]; positivity⟩
  simpa only [hw,sub_zero,one_mul,zero_div,add_zero] using
    (he n hn _ hi c x y f a).blind.attained e

end
end Tidal.Letter.Assembly
