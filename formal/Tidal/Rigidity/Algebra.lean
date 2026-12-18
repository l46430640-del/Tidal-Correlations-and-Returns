import Tidal.Rigidity.Quadratic

open Set Filter Topology Real
namespace Tidal.Rigidity
noncomputable section
open scoped Classical
open Turn Tidal.Frame
open Tides

/-! Both curvature scalars belong to the same finite
differential algebra as the radial variables. -/

variable (o : Orbit)

theorem coeff_mem : coeff o ∈ radial o := by
  unfold coeff
  by_atoms

theorem phase_mem : h o ∈ radial o ∧ z o ∈ radial o := by
  unfold h z tilt spin
  simp only [div_eq_mul_inv]
  constructor <;> by_atoms

theorem parts_mem :
    (fun x => a₀ o x.1) ∈ radial o ∧
    (fun x => a₁ o x.1) ∈ radial o ∧
    (fun x => a₂ o x.1) ∈ radial o := by
  have hJ : (fun x => o.j x.1) ∈ radial o := by unfold Orbit.j; by_atoms
  have hC : (fun x => wall o x.1) ∈ radial o := by unfold wall; by_atoms
  have he : (fun x => o.e x.1) ∈ radial o :=
    mem_add (mem_pow (by by_atoms)) (mem_pow hJ)
  unfold a₀ a₁ a₂ evenPart oddPart
  refine ⟨?_,?_,?_⟩ <;> by_atoms

theorem components : Closed (active o) (radial o) (even o) ∧ Closed (active o) (radial o) (odd o) := by
  obtain ⟨ha,hb,hc⟩ := parts_mem o
  obtain ⟨hh,hz⟩ := phase_mem o
  have hl := coeff_mem o
  constructor <;> apply stable
  all_goals first | unfold even realPart | unfold odd slopePart
  all_goals by_atoms

end
end Tidal.Rigidity
