import Tidal.Science.Profile
import Tidal.Science.Remaining

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! All the limiting procedures for one fixed pair of launch conditions.
In particular the first unequal bit is measured on both proper clocks
and compared with two independently stopped records. -/

open Timing
variable {A C x g τ : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}
variable (b : Logbook A C x) (c : ∀ ε, Logbook A C (Y ε))

structure Quantitative (D : Set ℝ) (b : Logbook A C x) (c : ∀ ε, Logbook A C (Y ε)) : Prop where
  fixed : ∀ n : ℕ, ∀ᶠ ε in 𝓝[D] 0, ∀ i < n, b.word i = (c ε).word i ∧ b.length i = (c ε).length i
  orders :
    Tendsto (fun ε => limUnder atTop (unequal b (c ε))) (𝓝[D] 0) (𝓝 (1/2)) ∧
    Tendsto (fun n => limUnder (𝓝[D] 0) (fun ε => unequal b (c ε) n)) atTop (𝓝 0)
  uniform :
    TendstoUniformlyOn (fun ε N => unequal b (c ε) N-ramp (horizon ε) N)
      (fun _ => 0) (𝓝[D] 0) (Ioi 0)
  lifetime : Tendsto (fun ε => first b (c ε)/horizon ε) (𝓝[D] 0) (𝓝 1)
  decimal : Tendsto (fun ε => first b (c ε)/(log (1/ε)/log 10)) (𝓝[D] 0) (𝓝 (log 10/h))
  earliest : ∀ᶠ ε in 𝓝[D] 0, First (fun i => b.word i ≠ (c ε).word i)
    (first b (c ε)) ∧ First (fun i => 1 ≤ ε*(b.continuants i).1^2) (b.alarm ε)
  prediction : (fun ε => (first b (c ε):ℝ)-b.alarm ε) =O[𝓝[D] 0] fun ε => log (m ε)
  quarter : Tendsto (fun ε => unequal b (c ε) (2*first b (c ε))) (𝓝[D] 0) (𝓝 (1/4))
  window : ∀ {ι : Type} {l : Filter ι} {e : ι → ℝ} {N M : ι → ℕ} {u v : ℝ},
    Tendsto e l (𝓝[D] 0) →
    Tendsto (fun i => N i/horizon (e i)) l (𝓝 u) →
    Tendsto (fun i => M i/horizon (e i)) l (𝓝 v) → u < v →
    Tendsto (fun i => (mistakes b (c (e i)) (M i)-mistakes b (c (e i)) (N i))/
      ((M i:ℝ)-N i)) l (𝓝 ((Crossover.scaled v-Crossover.scaled u)/(v-u)))
  fresh : ∀ {ι : Type} {l : Filter ι} {e : ι → ℝ} {w : ι → ℕ},
    Tendsto e l (𝓝[D] 0) → Tendsto (fun i => w i/log (horizon (e i))) l atTop →
    Tendsto (fun i => let j := first b (c (e i))
      (mistakes b (c (e i)) (j+w i)-mistakes b (c (e i)) j)/w i) l (𝓝 (1/2))
  clocks : ∀ τ > 0, ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, let j := first b (c ε)
    |b.clock τ j-m ε| ≤ K*log (m ε) ∧ |(c ε).clock τ j-m ε| ≤ K*log (m ε)
  runout : ∀ τ > 0, ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, let j := first b (c ε)
    Runout τ (b.remaining j) ε K (b.clock τ j/m ε) ∧
    Runout τ ((c ε).remaining j) ε K ((c ε).clock τ j/m ε)
  edge : ∀ τ > 0, ∀ r : Instrument, ∀ δ > 0, ∀ W : ℝ, ∃ K > 0, ∃ L₀ : ℝ,
    ∀ᶠ ε in 𝓝[D] 0, ∀ L ≥ L₀, Edge b (c ε) τ L r δ (m ε) W K
  critical : ∀ τ > 0, ∀ r : Instrument, ∃ K > 0, ∀ᶠ L in allowed 1 D,
    let d := c (amplitude 1 L)
    |(b.visible τ L r:ℝ)-first b d| ≤ K*log (sL L) ∧
    |(d.visible τ L r:ℝ)-first b d| ≤ K*log (sL L) ∧
    mistakes b d (paired b d τ L r) ≤ K*log (sL L)
  cutoff : ∀ τ > 0, ∀ r : Instrument, ∀ ρ > 0, (allowed ρ D).NeBot ∧
    Tendsto (fun L => (b.visible τ L r:ℝ)/sL L) (allowed ρ D) (𝓝 (1/h)) ∧
    Tendsto (fun L => ((c (amplitude ρ L)).visible τ L r:ℝ)/sL L) (allowed ρ D) (𝓝 (1/h)) ∧
    (1 < ρ → ∀ᶠ L in allowed ρ D, ∀ i < paired b (c (amplitude ρ L)) τ L r,
      b.word i = (c (amplitude ρ L)).word i) ∧
    Tendsto (fun L => unequal b (c (amplitude ρ L)) (paired b (c (amplitude ρ L)) τ L r))
      (allowed ρ D) (𝓝 (max (1-ρ) 0 / 2))

theorem Law.quantitative (p : Law x Y D) (hg : 0 < g) (hb : b.start.G ≤ g)
    (hc : ∀ ε ∈ D, (c ε).start.G ≤ g) : Quantitative D b c := by
  refine ⟨p.fixed b c,p.orders b c,p.uniform b c,p.lifetime b c,p.decimal b c,
    p.earliest b c,p.prediction b c,p.quarter b c,p.window b c,p.fresh_limit b c,
    fun τ hτ => ?_,fun τ hτ => ?_,fun τ hτ r δ hδ W => ?_,fun τ hτ r => ?_,
    fun τ hτ r ρ hρ => ⟨Timing.nonempty hρ p.toTrack,?_⟩⟩
  · obtain ⟨K,hK,ht⟩ := p.clocks A C hg hτ
    refine ⟨K,hK,?_⟩
    filter_upwards [ht,self_mem_nhdsWithin] with ε he hε
    rw [Letter.first_eq]
    exact ⟨he x (by simp) b hb,he (Y ε) (by simp) (c ε) (hc _ hε)⟩
  · obtain ⟨K,hK,ht⟩ := p.runout A C hg hτ
    refine ⟨K,hK,?_⟩
    filter_upwards [ht,self_mem_nhdsWithin] with ε he hε
    rw [Letter.first_eq]
    exact ⟨he x (by simp) b hb,he (Y ε) (by simp) (c ε) (hc _ hε)⟩
  · obtain ⟨K,hK,L₀,ht⟩ := p.edge A C hg hτ r hδ W
    refine ⟨K,hK,L₀,?_⟩
    filter_upwards [ht,self_mem_nhdsWithin] with ε he hε using
      he b (c ε) (fun _ => ⟨hb,hc _ hε⟩)
  · obtain ⟨K,hK,ht⟩ := p.critical A C hg hτ r
    refine ⟨K,hK,?_⟩
    filter_upwards [ht,(move one_pos).eventually self_mem_nhdsWithin] with L he hL using
      he b (c _) (fun _ => ⟨hb,hc _ hL⟩)
  apply p.crossover hρ hτ r (fun _ => b) (fun L => c (amplitude ρ L)) hg
  filter_upwards [(move hρ).eventually self_mem_nhdsWithin] with L hL _ using ⟨hb,hc _ hL⟩

end
end Tidal.Letter
