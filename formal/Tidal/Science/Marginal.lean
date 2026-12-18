import Tidal.Science.Test

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Statements entirely in terms of the entries of one record.
Use the same event of full probability for the two orders of the
observers. In particular the temporal correlation survives at each
location, not just on the unperturbed side. -/

variable {A C x y : ℝ} {S : Set ℝ} (b : Logbook A C x) (c : Logbook A C y)

def Empirical {E : Type} [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure E) (sample : (E → ℝ) → ℕ → ℝ) :=
  ∀ (F : E → ℝ), Measurable F → ∀ M, (∀ z, |F z| ≤ M) →
    (∀ᵐ z ∂μ, ContinuousAt F z) → Tendsto (sample F) atTop (𝓝 (∫ z, F z ∂μ))

def Forecast :=
  ∀ f : ℕ → ℝ, (∀ᶠ k in atTop, |f k-(2^b.rank k-1)| ≤ 1/10^(k+1)) →
    Tendsto (fun k => Watch.common Watch.future (f k) (1/10^(k+1))/((k:ℝ)+1))
      atTop (𝓝 (log 10/h)) ∧
    ∀ᶠ k in atTop, let e := 1/(10:ℝ)^(k+1)
      let n := Watch.common Watch.future (f k) e
      n ∈ Watch.disputed Watch.future (f k) e ∧
      ∀ y ∈ Watch.input (f k) e, ∀ i < n, Watch.future y i = b.word (k+(i+1))

structure Marginal : Prop where
  lifetime : StrictMono b.beat ∧ Tendsto b.beat atTop (𝓝[<] b.endTime)
  fair : ∀ i, Tendsto (frequency b b i i 0 0) atTop (𝓝 (1/2))
  memory : Tendsto (together b.twice b.twice) atTop (𝓝 Ranks.memory)
  excursions : ∀ u > 1, Tendsto (together (b.above u) (b.above u)) atTop (𝓝 (Ranks.tail u))
  selected : Tendsto (together b.picked b.picked) atTop (𝓝 Ranks.share)
  lengths : ∀ k, ∀ w : GaussWords k, Tendsto (fun N => distribution b b k N w w)
    atTop (𝓝 (gaussMass k w))
  uniform : Empirical phase (fun f N => (∑ i ∈ Finset.range N, f (b.rank i))/N)
  clock : ∀ τ > 0, Tendsto (fun k : ℕ => b.clock τ k/k) atTop (𝓝 h)
  forecast : Forecast b

namespace PairData
variable (p : PairData x y)
include p

include c in
theorem fair (i : Bool) : Tendsto (frequency b b i i 0 0) atTop (𝓝 (1/2)) := by
  have h' := (p.product b c 0 0 i false).add (p.product b c 0 0 i true)
  rw [show (1:ℝ)/4+1/4 = 1/2 by norm_num] at h'
  apply h'.congr
  intro n
  simp only [frequency,and_self,← mul_add,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  cases c.word (k+0) <;> simp

theorem uniform : Empirical phase (fun f N => (∑ i ∈ Finset.range N, f (b.rank i))/N) := by
  intro F hm M hf hc
  have hu := p.continuous.diag_limit b.follows b.follows Ranks.all_matched
    (F := fun z => F z.1) (hm.comp measurable_fst) (fun _ => hf _)
    (hc.mono fun _ he => he.comp continuousAt_fst)
  exact hu.congr fun n => Ranks.mean_all _ _ _ n

include c in
theorem marginal (hr : Watch.Regular S) (hx : x ∈ S) : Marginal b where
  lifetime := b.finite_lifetime
  fair := p.fair b c
  memory := (p.memory b c b).1
  excursions := fun _ hu => (p.excursions b c b hu).1
  selected := (p.picked b c b).1
  lengths := fun k w => by simpa only [Entropy.diagonal,if_true] using p.original b b w w
  uniform := p.uniform b
  clock := fun _ ht => b.speed ht hr hx
  forecast := fun _ => b.future p.left

end PairData

end
end Tidal.Letter
