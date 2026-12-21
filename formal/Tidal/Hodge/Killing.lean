import Tidal.Geometry.Expansion

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Hodge
noncomputable section
open scoped NNReal

open Geometry Weaver Tidal.Frame Axis
variable (s : Model) (p : Point) (a b : ℝ)

def orbit (a b : ℝ) : Frame.Vector := ⟨0,a,b,0⟩

def field (i : Axis) := s.eval p (orbit a b) i

/-- Frame components of the covariant derivative. The derivative
index is first and both the directional derivative and the connection
carry one factor of the lapse. -/
def covariant (i j : Axis) :=
  (s.act p i (fun q => field s q a b j) +
    contract (fun k => field s p a b k * s.connection p i k j))/s.N p

theorem transport (i j : Axis) :
    s.act p i (fun q => field s q a b j) =
      Frame.change (s.rates p) 0 i (field s p a b) j := by
  cases i with
  | O =>
    rw [Model.act,s.normal]
    exact HasDerivAt.deriv (s.time_row p (orbit a b) rfl j)
  | B =>
    rw [Model.act,s.horizontal]
    exact HasDerivAt.deriv (s.space_row p (orbit a b) rfl j)
  | _ => exact s.inactive p (by decide) (by decide) _

theorem commutes (i j : Axis) :
    covariant s p a b i j =
      contract (fun k => field s p a b k * s.connection p k i j)/s.N p := by
  rw [covariant,transport]
  congr 1
  simp only [contract,s.connection_eq]
  cases i <;> cases j <;> simp [Frame.change,timeRow,spaceRow,field,orbit,Model.eval,gamma] <;> ring

theorem killing (i j : Axis) :
    Frame.sign j * covariant s p a b i j + Frame.sign i * covariant s p a b j i = 0 := by
  simp only [commutes,contract,s.connection_eq,← mul_div_assoc,← add_div]
  rw [div_eq_zero_iff]
  left
  linear_combination field s p a b O * Frame.metric (s.rates p) O i j +
    field s p a b X * Frame.metric (s.rates p) X i j +
    field s p a b Y * Frame.metric (s.rates p) Y i j +
    field s p a b B * Frame.metric (s.rates p) B i j

end
end Tidal.Hodge
