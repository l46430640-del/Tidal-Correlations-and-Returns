import Tidal.CausalMap.Quotient
import Tidal.CausalMap.Reduced
import Tidal.Periods.Arrival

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

open Periods (Cylinder Phase fullMap)

def admissible (P a : ℝ) := {z : Phase P | a ≠ 0 ∨ z.1.1 ≠ 0 ∨ z.1.2.2 ≠ 0}
def sectionAt (P a : ℝ) (μ : Plane) := {z : Cylinder P | a ≠ 0 ∨ μ ≠ 0 ∨ z.2 ≠ 0}

theorem open_admissible (P a : ℝ) : IsOpen (admissible P a) :=
  (isOpen_ne_fun continuous_const continuous_const).union
    ((isOpen_ne_fun (by fun_prop) continuous_const).union (isOpen_ne_fun (by fun_prop) continuous_const))

theorem open_section (P a : ℝ) (μ : Plane) : IsOpen (sectionAt P a μ) :=
  (isOpen_ne_fun continuous_const continuous_const).union
    ((isOpen_ne_fun continuous_const continuous_const).union (isOpen_ne_fun continuous_snd continuous_const))

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

local instance : Measure.IsAddRightInvariant (volume : Measure Space) := by
  constructor
  intro z
  have hc (q : Plane) := measurePreserving_add_right (volume : Measure Plane) q
  exact (((hc z.1.1).prod (hc z.1.2)).prod (hc z.2)).map_eq

variable (h : Radial s r) (hw : Travel r.o l)
include h

theorem torus :
    let _ : Fact (0 < s.P) := ⟨s.period⟩
    Family (admissible s.P)
      (fun p => fullMap s.P (run s r hw p)) (fun p => fullMap s.P (undo s r hw p)) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  exact quotient (Periods.full s.P) (cover s r hw h)
    (fun p => Periods.respects (deck h hw p.1 p.2))
    (fun p => Periods.respects (reverse_deck h hw p.1 p.2))
    (open_admissible s.P) (fun _ _ => Iff.rfl)

theorem cylinder (μ : Plane) :
    let _ : Fact (0 < s.P) := ⟨s.period⟩
    Family (fun a => sectionAt s.P a μ)
      (fun p => Periods.reduced s.P (slice (run s r hw p) μ))
      (fun p => Periods.reduced s.P (slice (undo s r hw p) μ)) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  exact quotient (Periods.cylinder s.P) (plane h hw μ)
    (fun p => Periods.on_plane (deck_slice (deck h hw p.1 p.2) μ))
    (fun p => Periods.on_plane (deck_slice (reverse_deck h hw p.1 p.2) μ))
    (fun a => open_section s.P a μ) (fun _ _ => Iff.rfl)

end
end Tidal.CausalMap
