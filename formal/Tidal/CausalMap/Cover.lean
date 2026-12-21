import Tidal.CausalMap.Volume
import Tidal.CausalMap.Compact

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

def run (p : Parameter) := forward s r hw p.1 p.2
def undo (p : Parameter) := reverse s r hw p.1 p.2

theorem cover (h : Radial s r) : Family alive (run s r hw) (undo s r hw) := by
  refine ⟨Photon.open_alive,fun p => live s r hw p.1 p.2,fun p _ => fixed s r hw p.1 p.2,
    fun p => left s r hw p.1 p.2,fun p => right s r hw p.1 p.2,?_,?_,
    fun p => preserves s r hw p.1 p.2 h⟩
  · intro p z hz
    exact (continuous s r hw p.1 hz).comp (x := (p,z))
      (f := fun q : Parameter × Space => (q.1.1,q.1.2,q.2)) (by fun_prop)
  intro p z hz
  exact (continuous_inverse s r hw p.1 hz).comp (x := (p,z))
    (f := fun q : Parameter × Space => (q.1.1,q.1.2,q.2)) (by fun_prop)

theorem inverse_conserved (u : unitInterval) (a : ℝ) (z : Space) :
    (reverse s r hw u a z).1.1 = z.1.1 :=
  (conserved s r hw u a (reverse s r hw u a z)).symm.trans
    (congrArg (fun x : Space => x.1.1) (right s r hw u a z))

end
end Tidal.CausalMap
