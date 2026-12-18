import Tidal.Percentile.Assembly
import Tidal.Percentile.Stopping

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory
open scoped Classical ENNReal

namespace Assembly
open Timing

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

/-- Either physical cutoff gives the same distribution of empirical ranks.
The median overlap reads min(ρ,1), even after a vanishing common loss. -/
def Distribution (N : Assembly δ d C σ u S) :=
  ∀ l (x : Rider (Data.first d)) (y : Rider (Data.second d)),
    ∀ τ > 0, ∀ o : Instrument, ∀ ρ > 0, ∀ r > 0, ∃ η > 0,
    ∀ᶠ L in allowed ρ (N.changes l),
      let ε := amplitude ρ L
      let b := N.west l x
      let z := N.series l y ε
      let n := paired b z τ L o
      ∀ I ∈ keep η n, ∀ c, ∀ (f : Axes b) (a : Axes z),
        let g := ((N.model c l).world ε).g
        Percentile.Report (1-min ρ 1) r I (f.signal g) (a.signal g)

theorem Aligned.distribution (h : N.Aligned w) : N.Distribution := by
  intro l x y τ hτ o ρ hρ r hr
  obtain ⟨_,hx,hy,_⟩ := ((h.pairing 0 l x y).quantitative.cutoff τ hτ o ρ hρ)
  obtain ⟨hn,hw⟩ := Percentile.stopping hx hy
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (show (0:ℝ) < 1 by norm_num)
    (show 0 < r/17 by positivity))
  obtain ⟨hu,hv⟩ := lt_min_iff.mp ht'
  obtain ⟨η,hη,n₀,hg⟩ := h.percentiles l _ (half_pos ht)
  refine ⟨η,hη,?_⟩
  filter_upwards [(move hρ).eventually (hg.and self_mem_nhdsWithin),hn.eventually (eventually_ge_atTop n₀),
    Metric.tendsto_nhds.mp hw _ (half_pos ht)] with L he hm hl
  dsimp only
  intro I hI c f a
  rw [Real.dist_eq] at hl
  have hh := (he.1 _ hm I hI c x y f a).toSignal.shift hl.le
  rw [add_halves] at hh
  have hp := h.pairing c l x y
  exact hh.report (hp.here_all _ f) (hp.there_all _ (.inr he.2) a) ht hu (by linarith)

end Assembly

end
end Tidal.Letter
