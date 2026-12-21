import Tidal.Assembly.Cost
import Tidal.Balance.ReadPrice

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {j : ℕ}

/-- Either site recovers every transition value from local counts
and bits alone. The auxiliary partner drops out of the statistic. -/
theorem Aligned.measuredError (h : N.Aligned v) (l : S)
    (b : Logbook (u 0) C (Selection.record u l)) (hj : 0 < j) :
    ∃ F : ℕ → ℝ, (∀ m, Tendsto (Balance.samplePrice b m j) atTop (𝓝 (F m))) ∧
      Tendsto F atTop (𝓝 (Warning.error j)) := by
  obtain ⟨ε,_,hp⟩ := (N.model 0 l).selection.law.exists
  exact Balance.measured b (N.series l h.centers.2 ε) hp hj

end
end Tidal.Letter.Assembly
