import Tidal.Track.Ends
import Tidal.LocalWave.Continuation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Track
noncomputable section
open scoped NNReal

open Bounds Strip Soliton Singular
open LocalWave (fields Match)
variable {α : Type*} {s : Scale α} {δ G : ℝ} {A : α → ℝ} {k m : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {S : Submodule ℝ P} {d : Data α (ℂ × P)}

namespace Start
variable (q : Start s (plane S) (Jets.axis P) d A m δ G)
include q

theorem stages {k : ℕ} (hk : k ≤ m) :
    ∃ u Q, LocalWave.Continuation (q.timing.at_date hk) q.central.adjust.margins
      (Jets.axis P) (slice d A m k) u Q := by
  by_cases he : k = m
  · subst k
    obtain ⟨u,Q,h⟩ := adjusted_terminal q.central
    exact ⟨u,Q,LocalWave.terminal_model h,h,q.terminal_match h,.of_forall fun j =>
      le_refl (d.time A m j)⟩
  · have hl : k < m := lt_of_le_of_ne hk he
    obtain ⟨v,Q,hv⟩ := stages (Nat.succ_le_of_lt hl)
    obtain ⟨u,hu,hr⟩ := q.retreat hl hv.valid hv.initial
    exact hv.prolong (axis_real S) (axis_norm P) (q.timing.order hl)
      (q.timing.window hl) hu.exact hu.inverse hu.flux hu.last hr
termination_by m - k
decreasing_by omega

/-- One analytic family on the entire ray, before the (exponentially
small) finite dimensional correction of its initial jet. -/
theorem global :
    ∃ u Q, LocalWave.Continuation q.timing.late q.central.adjust.margins
      (Jets.axis P) (target d A m) u Q := by
  rw [← initial_trace]
  exact q.stages (Nat.zero_le m)

end Start

end
end Tidal.Track
