import Tidal.Science.JointTest
import Tidal.Science.Marginal

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Joint weak convergence of rank windows and all bounded tests of blocks
of the discrete marks (length,bit), with the same trimming convention. -/

variable {A C x y : ℝ} {s t : Ranks.Alignment}
variable (b : Logbook A C x) (c : Logbook A C y)

abbrev Marks (k : ℕ) := Fin k → (ℕ × Bool) × ℕ × Bool

structure Process (μ : Measure Pair) (s t : Ranks.Alignment) : Prop where
  ranks : Empirical (μ.map Ranks.ranks) (fun F => Ranks.mean F b.rank c.rank s t)
  blocks : ∀ k, Empirical (Ranks.blocks μ k)
    (fun F => Ranks.average F b.rank c.rank s t)
  discrete : ∀ k (F : Marks k → ℝ) (M : ℝ), (∀ w, |F w| ≤ M) →
    Tendsto (fun N => (∑ i ∈ Finset.range (s N).card, F (segment b c s t N i k))/(s N).card)
      atTop (𝓝 (∫ q, F (readout (Deviation.record k) q) ∂μ))

namespace PairData
variable (p : PairData x y)
include p

theorem independent_process (hs : Matching s t) : Process b c invariant s t where
  ranks _ hm _ hf hc := (p.continuous.along hs).ranks_limit b.follows c.follows hm hf hc
  blocks _ _ hm _ hf hc := (p.continuous.along hs).blocks_limit b.follows c.follows hm hf hc
  discrete k F _ hf := p.windows b c hs k F hf

include c in
theorem original_process (d : Logbook A C x) (hs : Matching s s) :
    Process b d Ranks.diagonal s s where
  ranks _ hm _ hf hc := (p.continuous.diag hs).ranks_limit b.follows d.follows hm hf hc
  blocks _ _ hm _ hf hc := (p.continuous.diag hs).blocks_limit b.follows d.follows hm hf hc
  discrete k F M hf := by
    let copy (w : Marks k) := fun i => ((w i).1,(w i).1)
    have hm : Measurable (fun q => F (readout (Deviation.record k) q)) :=
      (measurable_of_countable F).comp (record_label k).meas
    rw [Ranks.diagonal,integral_map Ranks.mirror_meas.aemeasurable hm.aestronglyMeasurable]
    have h := p.windows b c hs k (fun w => F (copy w)) (M := M) (fun w => hf _)
    apply h.congr
    intro N
    simp only [segment,copy,b.digits,d.digits,b.word_eq,d.word_eq]

end PairData

end
end Tidal.Letter
