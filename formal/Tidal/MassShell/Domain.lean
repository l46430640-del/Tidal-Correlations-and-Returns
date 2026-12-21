import Tidal.MassShell.Frame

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

theorem norm (s : Model) (a T : ℝ) (z : Space) :
    Frame.inner (enter s a T z).2.2 (enter s a T z).2.2 = -(a^2) := by
  unfold Frame.inner
  rw [neg_mul,← sq]
  simp only [enter]
  rw [sq_sqrt (by positivity)]
  ring

theorem past_of_live (s : Model) (T : ℝ) (hz : z ∈ alive a) :
    past a (enter s a T z).2.2 := by
  let w := enter s a T z
  have hd := norm s a T z
  refine ⟨?_,hd⟩
  change 0 < w.2.2 O
  have hp : 0 ≤ w.2.2 O := sqrt_nonneg _
  by_contra! hc
  have he := le_antisymm hc hp
  change Frame.inner w.2.2 w.2.2 = _ at hd
  rw [Frame.inner,he] at hd
  have hu : a = 0 ∧ w.2.2 X = 0 ∧ w.2.2 Y = 0 ∧ w.2.2 B = 0 := by
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [hd,sq_nonneg a,sq_nonneg (w.2.2 X),
      sq_nonneg (w.2.2 Y),sq_nonneg (w.2.2 B)]
  have hn : data s T w ∉ alive a := by
    have hm : (data s T w).1.1 = 0 := by
      ext i
      fin_cases i <;> simp [data,hu.2.1,hu.2.2.1]
    simp [alive,hu.1,hm,show (data s T w).1.2 1 = 0 by
      simp [data,Marked.pairing,hu.2.1,hu.2.2.1,hu.2.2.2]]
  exact hn ((data_enter s a T z).symm ▸ hz)

theorem live_of_past (s : Model) (T : ℝ) {w : State} (hv : past a w.2.2) :
    data s T w ∈ alive a := by
  have he := enter_data s T hv
  have hh := congrArg (fun u : State => u.2.2 O) he
  by_contra hn
  simp only [alive,mem_ofPred_eq,ne_eq,not_or,not_not] at hn
  have hm : (enter s a T (data s T w)).2.2 O = 0 := by
    simp [enter,hn.1,hn.2.1,hn.2.2,Marked.pairing]
  exact hv.1.ne (hm.symm.trans hh)

end
end Tidal.MassShell
