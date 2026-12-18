import Tidal.Pattern.Grid
import Tidal.Assembly.Observations

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

namespace Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

/-- The west signal may be taken from any of the solutions. The east
signal uses the perturbed rate, with arbitrary axes and marking choices. -/
def Patterns (N : Assembly δ d C σ u S) :=
  ∀ c l (x : Rider (Data.first d)) (y : Rider (Data.second d)),
    let p := N.model c l
    let b := N.west l x
    let r := N.series l y
    ∀ (t : ℝ) (a : Axes b) (e : ∀ ε, Axes (r ε)) (j : ℕ → Scan.Cut) (k : ℝ → ℕ → Scan.Cut),
      let X := a.signal (p.world t).g
      let Y ε := (e ε).signal (p.world ε).g
      Pattern.Freedom (N.changes l) (Scan.word X j) (Scan.lengths X j)
        (fun ε => Scan.word (Y ε) (k ε)) (fun ε => Scan.lengths (Y ε) (k ε))

theorem Aligned.patterns (h : N.Aligned w) : N.Patterns := by
  intro c l x y p b r t a e j k
  have z := h.pairing c l x y
  obtain ⟨E,hr,hl,hm⟩ := Alert.section_for p
  have ht (ε) (he : ε ∈ N.changes l) : l.val+ε ∈ E := by
    simpa only [step,if_pos he] using hm ε
  have hy (ε) (he : ε ∈ N.changes l) : Base (Selection.record u (l.val+ε)) := by
    rw [← N.rate_mem he]
    exact (N.model c (N.rate l ε)).selection.law.base
  obtain ⟨ha,hb⟩ := (h.west c l x t).scan a j
  refine Pattern.freedom p.selection.law.base z.statistics.localLaw hr hl
    (h.full l).2.2 ht hy ha hb (fun ε he => ?_) (fun ε he => ?_)
  · have hv := ((z.there_all ε (.inr he) (e ε)).bits (k ε)).trans (r ε).word_eq
    simpa only [phases,step,if_pos he] using hv
  have hv := ((z.there_all ε (.inr he) (e ε)).digits (k ε)).trans (r ε).digits
  simpa only [phases,step,if_pos he] using hv

end Assembly

end
end Tidal.Letter
