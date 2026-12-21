import Tidal.Polarity.Transfer
import Tidal.Ranks.Patterns

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}

/-- The hypotheses used for the two-site law already give the full
one-site test class. No exceptional phases are added. -/
theorem resolved (h : Ranks.Resolved (x,y)) : Typical x := by
  intro g hm C hf hc
  let F := fun w : Ranks.Window 1 => g (w 0).1
  have he : ∀ᵐ p ∂Ranks.diagonal, ContinuousAt F (Ranks.ideal 1 p) := by
    rw [← Ranks.fst_diag] at hc
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hc] with p hp
    apply (show ContinuousAt g (Ranks.ideal 1 p 0).1 from hp).comp (f := fun w : Ranks.Window 1 => (w 0).1)
    exact continuousAt_fst.comp (continuousAt_apply _ _)
  have hl := (h.diag Ranks.all_matched).limit (Ranks.exact_phase _) (Ranks.exact_phase _)
    (F := F) (fun w => hf _) he
  rw [← Ranks.fst_diag,integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
  change Tendsto (Ranks.mean (fun p => g p.1) (fun i => gaussMap^[i] x)
    (fun i => gaussMap^[i] x) Ranks.allEntries Ranks.allEntries) _ _ at hl
  exact hl.congr fun n => by rw [Ranks.mean_all,formula]

end
end Tidal.Polarity
