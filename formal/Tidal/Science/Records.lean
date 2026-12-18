import Tidal.Science.Process

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The before and after laws refer to the same untouched record.
The statements use ranks and measured passage counts, not the
unobserved coordinates of the radial initial data. -/

variable {A C x y : ℝ} {D S : Set ℝ} {Y : ℝ → ℝ}
variable (b : Logbook A C x) (c : Logbook A C y)

structure Accord : Prop where
  localLaw : Marginal c
  bits : b.word = c.word
  lengths : b.length = c.length
  frequencyLimit : ∀ i j, Tendsto (frequency b c i j 0 0) atTop (𝓝 (if i = j then 1/2 else 0))
  ranks : ∀ s, Matching s s → Process b c Ranks.diagonal s s
  joint : ∀ k, ∀ u v : GaussWords k, Tendsto (fun N => distribution b c k N u v)
    atTop (𝓝 (Entropy.diagonal k u v))
  information : ∀ τ > 0, Tendsto (fun k => shared (Entropy.diagonal k)/b.clock τ k) atTop (𝓝 1)
  memory : Tendsto (together b.twice c.twice) atTop (𝓝 Ranks.memory)
  excursions : ∀ u > 1, Tendsto (together (b.above u) (c.above u)) atTop (𝓝 (Ranks.tail u))
  selected : Tendsto (together b.picked c.picked) atTop (𝓝 Ranks.share)
  counts : ∀ K > 0, |passages b K - passages c K| ≤ 2
  check : Tendsto (fun i => residuals b c i/(1/10^(i+1))) atTop (𝓝 0)
  precision : ∀ a ∈ Ioo 0 h, ∀ᶠ i in atTop, |residuals b c i| ≤ Timing.precision a i

structure Separated : Prop where
  localLaw : Marginal c
  frequencyLimit : ∀ i j a d, Tendsto (frequency b c i j a d) atTop (𝓝 (1/4))
  ranks : ∀ s t, Matching s t → Process b c invariant s t
  joint : ∀ k, ∀ u v : GaussWords k, Tendsto (fun N => distribution b c k N u v)
    atTop (𝓝 (independent k u v))
  information : ∀ τ > 0, Tendsto (fun k => shared (independent k)/b.clock τ k) atTop (𝓝 0)
  mismatches : Tendsto (unequal b c) atTop (𝓝 (1/2))
  trimmed : ∀ s t, Matching s t → Tendsto (deleted b c s t) atTop (𝓝 (1/2))
  memory : Tendsto (together b.twice c.twice) atTop (𝓝 (Ranks.memory^2))
  excursions : ∀ u > 1, Tendsto (together (b.above u) (c.above u)) atTop (𝓝 (Ranks.tail u^2))
  selected : Tendsto (together b.picked c.picked) atTop (𝓝 (Ranks.share^2))
  counts : ∀ τ > 0, Divergence b c τ
  check : ∀ᶠ i in atTop, 1/10^(i+1) < |residuals b c i|
  threshold : ∀ a : ℝ, 0 ≤ a → ((∃ᶠ i : ℕ in atTop, |residuals b c i| ≤ 1/(i+1:ℝ)^a) ↔ a ≤ 1)
  critical : ∀ a > 0, ∃ᶠ i : ℕ in atTop, (i+1:ℝ)*|residuals b c i| < a
  falseMatches : ∀ s t, Matching s t → ∀ (w : ℕ → ℝ) η, 0 ≤ η → Tendsto w atTop (𝓝 η) →
    ∀ u > η/log 2, ∀ᶠ N in atTop, accepted b c s t w N < u
  vanishing : ∀ s t, Matching s t → ∀ w, Tendsto w atTop (𝓝 0) →
    Tendsto (accepted b c s t w) atTop (𝓝 0)

include c in
theorem PairData.accord (p : PairData x y) (hr : Watch.Regular S) (hx : x ∈ S)
    (hd : Diagonal x) {z : ℝ} (d : Logbook A C z) (hz : z = x) (ha : b.a = d.a) :
    Accord b d := by
  subst z
  exact {
    localLaw := p.marginal d c hr hx
    bits := b.word_eq.trans d.word_eq.symm
    lengths := b.digits.trans d.digits.symm
    frequencyLimit := diagonal_frequency b hd d
    ranks := fun _ hs => p.original_process b c d hs
    joint := fun _ => p.original b d
    information := fun _ ht => (b.nat ht hr hx).1
    memory := (p.memory b c d).1
    excursions := fun _ hu => (p.excursions b c d hu).1
    selected := (p.picked b c d).1
    counts := fun _ hk => frozen b d ha hk
    check := decimal_test b d hr hx
    precision := fun _ h => synchronized b d hr hx h.1 h.2 }

structure Statistics (D : Set ℝ) (b : Logbook A C x) (r : ∀ ε, Logbook A C (Y ε)) : Prop where
  localLaw : Marginal b
  original : Accord b (r 0)
  changes : ∀ ε ∈ D, Separated b (r ε)
  singular : invariant.map Ranks.ranks ⟂ₘ Ranks.diagonal.map Ranks.ranks

theorem Law.statistics (p : Law x Y D) (r : ∀ ε, Logbook A C (Y ε)) (ha : b.a = (r 0).a) :
    Statistics D b r := by
  obtain ⟨S,hr,hx,hy⟩ := p.control
  obtain ⟨t,_,pt⟩ := p.exists
  refine ⟨pt.marginal b (r t) hr hx,pt.accord b (r t) hr hx p.original (r 0) p.zero ha,
    fun ε hε => ?_,Ranks.singular⟩
  have q := p.perturbed ε hε
  exact {
    localLaw := (p.reverse ε hε).marginal (r ε) b hr (hy ε hε)
    frequencyLimit := fun i j a d => q.product b (r ε) a d i j
    ranks := fun _ _ hs => q.independent_process b (r ε) hs
    joint := fun _ => q.law b (r ε)
    information := fun _ ht => (b.nat ht hr hx).2
    mismatches := (q.mismatches b (r ε) Ranks.all_matched).1
    trimmed := fun _ _ hs => (q.mismatches b (r ε) hs).2
    memory := (q.memory b (r ε) b).2
    excursions := fun _ hu => (q.excursions b (r ε) b hu).2
    selected := (q.picked b (r ε) b).2
    counts := fun _ ht => p.counts hε ht b (r ε)
    check := q.eventual_rejection b (r ε)
    threshold := fun _ ha => q.threshold b (r ε) ha
    critical := fun _ ha => q.critical b (r ε) ha
    falseMatches := fun _ _ hs _ _ hη hw _ hu => q.false_matches b (r ε) hs hw hη hu
    vanishing := fun _ _ hs _ hw => q.vanishing b (r ε) hs hw }

end
end Tidal.Letter
