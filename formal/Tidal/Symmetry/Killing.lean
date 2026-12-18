import Tidal.Vacuum.World

open Set Filter Topology Real
namespace Tidal.Symmetry
noncomputable section
open Tidal.Frame Tidal.Vacuum Tidal.Weaver
open Axis
open scoped ContDiff Classical

/-! Killing equation, Gram determinant and twist of the two coordinate
translations. Coordinate increments in the orbit plane are lifted to
the cover, so no choice of a fundamental parallelogram enters. -/

variable {g : Weaver.Metric} {p : Point}

def field (g : Weaver.Metric) (a b : ℝ) (p : Point) :=
  eval g p ⟨0,a,b,0⟩

def nabla (g : Weaver.Metric) (p : Point) (i : Axis)
    (w : Point → Axis → ℝ) (k : Axis) :=
  (D g p i (fun q => w q k) + contract fun j => w p j*gamma (rates g p) i j k)/N g p

theorem orbit_norm (g : Weaver.Metric) (p : Point) (a b : ℝ) :
    let v := field g a b p
    Frame.inner v v = (U g p*(a+g.A p*b))^2 + (V g p*b)^2 := by
  simp only [Frame.inner,field,eval]
  ring

theorem spacelike (g : Weaver.Metric) (hp : 0 < p.1) {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    Frame.inner (field g a b p) (field g a b p) > 0 := by
  rw [orbit_norm]
  by_cases hb : b = 0
  · rw [hb,mul_zero,add_zero]
    exact add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero (mul_ne_zero (Upos g p).ne' (h.resolve_right (not_not.mpr hb)))) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero (Vpos g hp).ne' hb))

theorem cell (g : Weaver.Metric) (p : Point) :
    let v := field g 1 0 p
    let w := field g 0 1 p
    Frame.inner v v * Frame.inner w w - Frame.inner v w ^ 2 = p.1^2 := by
  simp only [Frame.inner,field,eval]
  linear_combination congrArg (fun t : ℝ => t^2) (Vacuum.area g p)

variable (s : Cylinder g) (hp : 0 < p.1)
include s hp

private theorem coordinate (a b : ℝ) (i k : Axis) :
    D g p i (fun q => field g a b q k) =
      change (rates g p) 0 i (field g a b p) k := by
  cases i with
  | O => exact HasDerivAt.deriv (time_row s hp ⟨0,a,b,0⟩ rfl k)
  | B => exact HasDerivAt.deriv (space_row s hp ⟨0,a,b,0⟩ rfl k)
  | _ => rfl

/-- A constant orbit translation commutes with every frame vector.
Torsion freeness reverses the two entries in the connection. -/
theorem translation (a b : ℝ) (i k : Axis) :
    nabla g p i (field g a b) k =
      (field g a b p Axis.X * gamma (rates g p) Axis.X i k +
       field g a b p Y * gamma (rates g p) Y i k)/N g p := by
  rw [nabla,coordinate s hp,contract]
  cases i <;> cases k <;> simp [change,timeRow,spaceRow,field,eval,gamma] <;> ring

theorem killing (a b : ℝ) (i j : Axis) :
    Frame.sign j * nabla g p i (field g a b) j +
    Frame.sign i * nabla g p j (field g a b) i = 0 := by
  rw [translation s hp,translation s hp,← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_eq_zero_iff.mpr
  left
  linear_combination field g a b p Axis.X * Frame.metric (rates g p) Axis.X i j +
    field g a b p Y * Frame.metric (rates g p) Y i j

/-- Contract the oriented four-volume with the two commuting fields.
Only the O,B minor remains, with O pointing to the past. -/
def flux (g : Weaver.Metric) (p : Point) (a b : ℝ) :=
  let v := field g 1 0 p
  let w := field g 0 1 p
  (v Axis.X*w Y-v Y*w Axis.X) *
    (nabla g p O (field g a b) B+nabla g p B (field g a b) O)

theorem twist (a b : ℝ) : flux g p a b = b := by
  simp only [flux,translation s hp,field,eval,mul_zero,add_zero,zero_add,mul_one,
    zero_mul,sub_zero,Vacuum.area,← add_div,gamma]
  convert! Vacuum.twist_eq g hp a b using 1
  simp only [Vacuum.twist,gamma]
  ring

end
end Tidal.Symmetry
