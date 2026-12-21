import Tidal.Hodge.Killing
import Tidal.Hodge.Volume

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Hodge
noncomputable section
open scoped NNReal

open Geometry Weaver Tidal.Frame Axis
variable (s : Model) (p : Point) (a b : ℝ)

/-- Evaluate the first two slots of the oriented volume on the two
marked Killing fields, in their given order. -/
def normalPair (k l : Axis) :=
  contract (fun i => contract (fun j =>
    volumeForm i j k l * field s p 1 0 i * field s p 0 1 j))

theorem normal_area (k l : Axis) :
    normalPair s p k l = Model.R p * volumeForm X Y k l := by
  have hx : volumeForm X X k l = 0 := by linarith only [flip X X k l]
  simp [normalPair,contract,field,Model.eval,orbit,hx,← s.area p]
  ring

theorem transverse (f : Axis → Axis → ℝ) :
    contract (fun k => contract (fun l => normalPair s p k l*f k l)) =
      Model.R p * (f O B - f B O) := by
  have hv (k l : Axis) : volumeForm X Y k l =
      if k = O ∧ l = B then 1 else if k = B ∧ l = O then -1 else 0 := by
    cases k <;> cases l <;>
      simp [volumeForm,Gauge.pair,leg,Boost.wedge,space,plus,minus,Fin.sum_univ_three]
  simp [contract,normal_area,hv]
  ring

/-- The sign uses the same orientation as the magnetic tidal tensor.
The derivative index occupies the fourth slot of the volume form. -/
def twist :=
  contract (fun k => contract (fun l =>
    normalPair s p k l * (Frame.sign l * covariant s p a b l k)))

theorem component : twist s p a b = s.twistForm p a b := by
  rw [twist,transverse]
  simp [commutes,s.connection_eq,gamma,Model.twistForm,contract,field,Model.eval,orbit,Frame.sign]
  ring

theorem oriented : twist s p a b = s.K*b ∧
    contract (fun k => contract (fun l =>
      normalPair s p k l * (Frame.sign k * covariant s p a b k l))) = -(s.K*b) := by
  have he := (component s p a b).trans (s.twist_eq p a b)
  refine ⟨he,?_⟩
  rw [← he,twist,transverse,transverse]
  ring

theorem exterior : twist s p a b =
    Model.R p * (covariant s p a b O B + covariant s p a b B O) := by
  rw [twist,transverse]
  simp only [Frame.sign]
  ring

theorem rate : Model.R p * (covariant s p a b O B + covariant s p a b B O) = s.K*b :=
  (exterior s p a b).symm.trans (oriented s p a b).1

end
end Tidal.Hodge
