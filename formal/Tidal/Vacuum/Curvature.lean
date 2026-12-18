import Tidal.Vacuum.Rows

open Set Filter Topology Real
namespace Tidal.Vacuum
noncomputable section
open Tidal.Frame Tidal.Domain Tidal.Weaver
open scoped Classical ContDiff

/-! The two inactive coordinates generate the torus. Differentiate
the coframe at fixed coordinate vector before inserting the frame
at the point. The diagonal entries of this array cancel in the bracket. -/

open Axis
variable {g : Weaver.Metric} {p : Point}

def D (g : Weaver.Metric) (p : Point) (i : Axis) (f : Scalar) : ℝ := match i with
  | O => deriv (fun t => f (Weaver.line p (time p) t)) 0
  | B => deriv (fun t => f (Weaver.line p (side g p) t)) 0
  | _ => 0

def row (g : Weaver.Metric) (p : Point) (i j k : Axis) :=
  D g p i (fun q => eval g q (dual g p j) k)

def comm (g : Weaver.Metric) (p : Point) (i j k : Axis) :=
  row g p j i k - row g p i j k

def grad (g : Weaver.Metric) (p : Point) (i j k l : Axis) :=
  N g p * D g p i (fun q => gamma (rates g q) j k l/N g q)

def riemann (g : Weaver.Metric) (p : Point) (i j k l : Axis) :=
  let Γ := gamma (rates g p)
  grad g p i j k l - grad g p j i k l + contract fun m =>
    Γ j k m * Γ i m l - Γ i k m * Γ j m l - comm g p i j m * Γ m k l

theorem quotient {v : Point} {f : Scalar} {a b : ℝ} (hp : 0 < p.1)
    (hf : Along p v f (a+b*f p)) (hn : Along p v (N g) (b*N g p)) :
    N g p * deriv (fun t => f (Weaver.line p v t)/N g (Weaver.line p v t)) 0 = a := by
  have hl := Npos g hp
  have h := hf.div hn hl.ne'
  unfold Along at h
  rw [h.deriv]
  field_simp
  ring

variable (s : Cylinder g) (hp : 0 < p.1)
include s hp

theorem row_eq {i j : Axis} (h : i ≠ j) (k : Axis) :
    row g p i j k = change (rates g p) 0 i (fun a => if j = a then 1 else 0) k := by
  rw [← funext (coframe s hp j)]
  cases i with
  | O => exact HasDerivAt.deriv (time_row s hp (dual g p j)
      (by cases j <;> first | rfl | exact (h rfl).elim) k)
  | B => exact HasDerivAt.deriv (space_row s hp (dual g p j)
      (by cases j <;> first | rfl | exact (h rfl).elim) k)
  | _ => rfl

theorem bracket_eq (i j k : Axis) : comm g p i j k = bracket (rates g p) i j k := by
  by_cases h : i = j
  · subst j
    cases i <;> simp [comm,bracket]
  rw [comm,row_eq s hp (Ne.symm h),row_eq s hp h]
  cases i <;> cases j <;> cases k <;> simp [Frame.change,timeRow,spaceRow,bracket]

theorem connection (i j k : Axis) :
    2*Frame.sign k*gamma (rates g p) i j k =
    Frame.sign k*comm g p i j k - Frame.sign i*comm g p j k i +
      Frame.sign j*comm g p k i j := by
  simp only [bracket_eq s hp,koszul]

theorem grad_eq (i j k l : Axis) : grad g p i j k l = derivative (jet g p) i j k l := by
  cases i with
  | O => exact quotient hp ((time_slope s hp).connection j k l) (TN s hp)
  | B => exact quotient hp ((side_slope s hp).connection j k l) (XN s hp)
  | _ => simp [grad,D,derivative]

theorem riemann_eq (i j k l : Axis) : riemann g p i j k l = curvature (jet g p) i j k l := by
  simp only [riemann,bracket_eq s hp,grad_eq s hp]
  rfl

theorem coordinate_vacuum (i j : Axis) :
    (contract fun m => riemann g p m i j m) = 0 := by
  simp only [riemann_eq s hp]
  exact vacuum g p i j

end
end Tidal.Vacuum
