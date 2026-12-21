import Tidal.Tube.Gaps
import Tidal.Tube.Uniform

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tube
noncomputable section
open scoped NNReal

open Real BianchiIX Deviation Calibration Letter
open Mixing (I)
open scoped Classical ENNReal
variable {w : ℕ → ℝ} {A B C D x y : ℝ}

theorem bounded (b : Logbook A C x) (c : Logbook B D y)
    (h : ¬∃ᶠ i in atTop, |residuals b c i| ≤ w i) :
    ∃ N, ∀ n ≥ N, count b c w n = count b c w N := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp h)
  refine ⟨N,fun n hn => ?_⟩
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simpa [count,Finset.range_add_one,Finset.filter_insert,hN n hn] using ih

/-- All conclusions concern the same phase pair. The regular slices
and the bounds for the two observations can be chosen independently. -/
structure Agreement (b : Logbook A C x) (c : Logbook B D y) (w : ℕ → ℝ) : Prop where
  finite : Summable w → ∃ N, ∀ n ≥ N, count b c w n = count b c w N
  infinite : ¬Summable w → Tendsto (fun n => (count b c w n:ℝ)/expected w n) atTop (𝓝 1)
  thin : ¬Summable w → Tendsto w atTop (𝓝 0) →
    Tendsto (fun n => (count b c w n:ℝ)/budget w n) atTop (𝓝 coefficient)
  powers : ∀ a : ℝ, 0 ≤ a →
    ((∃ᶠ i : ℕ in atTop, |residuals b c i| ≤ 1/(i+1:ℝ)^a) ↔ a ≤ 1)
  harmonic : LogLaw b c
  deletions : ∀ s t : Ranks.Alignment, Matching s t → ∀ ε > 0,
    ∀ᶠ n in atTop, ∀ u ≥ 0, |fraction b c s t n u-probability u| < ε

def Laws (w : ℕ → ℝ) (p : Pair) :=
  ∀ A B C D, ∀ b : Logbook A C p.1, ∀ c : Logbook B D p.2, Agreement b c w

theorem laws (hw : ∀ i, w i ∈ I) : ∀ᵐ p ∂area, Laws w p := by
  filter_upwards [Letter.pairs,reliable hw,reliable (Recurrence.power_mem zero_le_one),
    Recurrence.trial hw] with p hp hr hc ht A B C D b c
  exact ⟨fun hs => bounded b c (fun h => ((hp.schedule b c hw ht).mp h) hs),
    fun hd => hr.rate hw b c (expected_grows hw hd),
    fun hd hl => hr.shrinking hw b c hl hd,
    fun _ => hp.threshold b c,hc.logarithmic b c,fun _ _ hs _ => uniform b c hp hs⟩

/-- Even when the first two eras and the order of the records are
chosen after inspection. A countable list of schedules is allowed. -/
theorem accidental {W : ℕ → ℕ → ℝ} (hw : ∀ k i, W k i ∈ I) :
    ∀ᵐ p ∂area, ∀ i j k, Laws (W k) (moves i j p) ∧ Laws (W k) (moves j i p.swap) := by
  have ha : invariant ≪ area :=
    gaussMeasure_absolutelyContinuous.prod gaussMeasure_absolutelyContinuous
  have he : ∀ᵐ p ∂area, ∀ i j k, Laws (W k) (moves i j p) := by
    refine ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun k => ?_)))
    have hp : MeasurePreserving (moves i j) invariant invariant :=
      (measurePreserving_gaussMap.iterate i).prod (measurePreserving_gaussMap.iterate j)
    exact area_ac.ae_le (hp.quasiMeasurePreserving.ae (ha.ae_le (laws (hw k))))
  filter_upwards [he,Measure.measurePreserving_swap.quasiMeasurePreserving.ae he]
    with p hp hq i j k using ⟨hp i j k,hq j i k⟩

end
end Tidal.Tube
