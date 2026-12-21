import Tidal.CausalMap.Joint
import Tidal.Transport.Exact
import Tidal.Photon.Regular

open Set Filter Topology Metric MeasureTheory
namespace Tidal.CausalMap
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica
open Pilot (Plane jump Deck)
open Liouville Transport
open Scattering (Space FinalGauge exists_gauge)
open Volterra (Exact Through Trajectory)
open Optical (Travel)
open Photon (alive)
open scoped Classical ContDiff
variable {s : Model} {r : Reference} {a b l t T : ℝ} {u : unitInterval}
  {g : FinalGauge r.o r.offset} {μ q : Plane} {z w : Space}

variable (s r) (hw : Travel r.o l)

theorem exact_null (hu : u ≠ 1) (hz : z ∈ alive 0) :
    Exact Optical.form (forward s r hw u 0) (fun _ => 0) z :=
  descend (Photon.finite_exact hw r.offset hu ((encode_live s r 0 z).mpr hz))
    (encode_forward s r hw u 0) (fun _ => mul_zero _)

theorem smooth_back (hu : u ≠ 1) (hz : z ∈ alive 0) :
    ContDiffAt ℝ ∞ (reverse s r hw u 0) z :=
  (smooth_decode s r).contDiffAt.comp z ((Photon.finite_inverse hw r.offset hu
    ((encode_live s r 0 z).mpr hz)).comp z (smooth_encode s r).contDiffAt)

theorem regular_iff (g : FinalGauge r.o r.offset) (z : Space) :
    Optical.mechanical g (encode s r z) ≠ 0 ↔ rest s r g z ≠ 0 := by
  rw [mechanical]
  simp [(scale_pos s r).ne']

theorem terminal_null (g : FinalGauge r.o r.offset)
    (hz : rest s r g (forward s r hw 1 0 z) ≠ 0) :
    Exact Optical.form (forward s r hw 1 0) (fun _ => 0) z := by
  rw [← regular_iff,encode_forward] at hz
  exact descend (Photon.terminal_exact hw g hz) (encode_forward s r hw 1 0) (fun _ => mul_zero _)

theorem inverse_null (g : FinalGauge r.o r.offset) (hz : rest s r g z ≠ 0) :
    ContDiffAt ℝ ∞ (reverse s r hw 1 0) z :=
  (smooth_decode s r).contDiffAt.comp z ((Photon.terminal_inverse hw g
    ((regular_iff s r g z).mpr hz)).comp z (smooth_encode s r).contDiffAt)

end
end Tidal.CausalMap
