import Tidal.MassShell.Limit
import Tidal.MassShell.Physical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MassShell
noncomputable section
open scoped NNReal

open Weaver (Point)
open Real Geometry Replica Tidal.Frame Frame.Axis
open Pilot (Plane)
open Scattering (Space)
open Photon (alive)
open Optical (Travel)
open Transport (Radial)
open Particle (Velocity acceleration)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {a b l t T : ℝ} {z : Space}

variable {w : State} {x : ℝ → State} (h : Radial s r) (hw : Travel r.o l)
include h hw

theorem launched (hp : past a w.2.2) :
    Geodesic s w (orbit s r hw a (data s s.A w)) := by
  have h0 := runs h hw (live_of_past s s.A hp)
  rwa [enter_data s s.A hp] at h0

theorem tend (hp : past a w.2.2) (hx : Geodesic s w x) :
    (∀ t ≥ 0, past a (x t).2.2) ∧
    Tendsto (fun t => data s (s.A+t) (x t)) atTop
      (𝓝 (CausalMap.forward s r hw 1 a (data s s.A w))) := by
  have he := unique hx (launched h hw hp)
  have hz := live_of_past s s.A hp
  constructor
  · intro t ht
    rw [he ht]
    exact inside s r hw hz t
  apply (ending hw h hz).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [he ht]

/-- On the universal cover one admissible limiting covector and position
determine one initial state, even for light rays with zero terminal
mechanical momentum. The whole geodesic is then unique on the half-line. -/
theorem terminal (hz : z ∈ alive a) :
    ∃! w : State, past a w.2.2 ∧ ∃ x, Geodesic s w x ∧
      Tendsto (fun t => data s (s.A+t) (x t)) atTop (𝓝 z) := by
  let y := CausalMap.reverse s r hw 1 a z
  have hy : y ∈ alive a := (CausalMap.reverse_live s r hw 1 a z).mpr hz
  refine ⟨enter s a s.A y,⟨past_of_live s s.A hy,orbit s r hw a y,runs h hw hy,?_⟩,?_⟩
  · have he := ending hw h hy
    rwa [show CausalMap.forward s r hw 1 a y = z from CausalMap.right s r hw 1 a z] at he
  rintro v ⟨hp,x,hx,ht⟩
  have he := tendsto_nhds_unique (tend h hw hp hx).2 ht
  have hm : data s s.A v = y := by
    unfold y
    rw [← he,CausalMap.left s r hw 1 a]
  rw [← hm,enter_data s s.A hp]

end
end Tidal.MassShell
