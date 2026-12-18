import Tidal.Percentile.Blind
import Tidal.Assembly.Pairing
import Tidal.Sensor.Sites

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory
open scoped Classical ENNReal

namespace Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

/-- A common error bound before the observers, axes, thresholds,
retained positions or even the number of observed eras are chosen. -/
def Percentiles (N : Assembly δ d C σ u S) :=
  ∀ l, ∀ ρ > 0, ∃ η > 0, ∃ n₀ : ℕ, ∀ᶠ ε in 𝓝[N.changes l] 0,
    ∀ n ≥ n₀, ∀ I ∈ keep η n, ∀ c, ∀ (x : Rider (Data.first d)) (y : Rider (Data.second d)),
    ∀ (f : Axes (N.west l x)) (a : Axes (N.series l y ε)),
    let g := ((N.model c l).world ε).g
    Percentile.Report (Percentile.weight ε n) ρ I (f.signal g) (a.signal g)

theorem Aligned.percentiles (h : N.Aligned w) : N.Percentiles := by
  intro l ρ hρ
  let p := N.model 0 l
  have hd := p.setup.arcs
  let x₀ : Rider (Data.first d) := ⟨d,⟨1,0,0,0⟩,⟨le_rfl,by linarith [hd.short]⟩,
    by norm_num [Particle.Velocity.unit]⟩
  let y₀ : Rider (Data.second d) := ⟨π+d,x₀.v,⟨le_rfl,by linarith [hd.short]⟩,x₀.unit⟩
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (show (0:ℝ) < 1 by norm_num)
    (show 0 < ρ/17 by positivity))
  obtain ⟨hs₀,hb₀⟩ := lt_min_iff.mp ht'
  let r := t/108
  have hr : 0 < r := by unfold r; positivity
  have hs : r < 1 := by unfold r; linarith only [hs₀]
  obtain ⟨k,hk⟩ := Percentile.fine hr
  obtain ⟨m,hm⟩ := Percentile.recorded (h.pairing 0 l x₀ y₀) hk hr
  obtain ⟨L,hL⟩ := Percentile.measured (u 0) C hd.buffer hr
  obtain ⟨M,hM⟩ := exists_nat_gt (((k:ℝ)+L)/r)
  refine ⟨r,hr,max M m+1,?_⟩
  filter_upwards [hm,self_mem_nhdsWithin] with ε he hz n hn I hI c x y f a
  have hh : (k:ℝ)+L ≤ r*n := by
    rw [← div_le_iff₀' hr]
    exact hM.le.trans (by exact_mod_cast (by omega : M ≤ n))
  have hp := h.pairing c l x y
  obtain ⟨⟨hu,hu'⟩,hv,hv'⟩ := hp.sites ε (.inr hz)
  have h₁ := hp.here_all ε f
  have h₂ := hp.there_all ε (.inr hz) a
  refine Percentile.Signal.report ?_ h₁ h₂ ht hs₀ (by linarith only [hb₀])
  exact Percentile.signal h₁ h₂ hk hr hs (by unfold r; linarith) he.1 (by omega) hh hI
    (he.2 n (by omega)) (hL hu hu' h₁) (hL hv hv' h₂)

end Assembly

end
end Tidal.Letter
