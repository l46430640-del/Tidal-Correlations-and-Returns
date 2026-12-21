import Tidal.Geometry.Rows
import Tidal.Geometry.Slope

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Geometry
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Tidal.Frame
open scoped ContDiff ENat
namespace Model
variable (s : Model) (p : Point)

open Axis

/-- Differentiate at fixed coordinate components along N times the
dual vector. Only the logarithmic time and angle coordinates are active. -/
def direction (i : Axis) : Point := (s.N p*(s.dual p i).o,s.N p*(s.dual p i).b)
def act (i : Axis) (f : Scalar) :=
  deriv (fun t => f (Weaver.line p (s.direction p i) t)) 0
def row (i j k : Axis) := s.act p i (fun q => s.eval q (s.dual p j) k)
def comm (i j k : Axis) := s.row p j i k - s.row p i j k

/-- N times the Levi-Civita coefficients, obtained by the Koszul formula. -/
def connection (i j k : Axis) :=
  (Frame.sign k*s.comm p i j k - Frame.sign i*s.comm p j k i +
    Frame.sign j*s.comm p k i j)/(2*Frame.sign k)

def grad (i j k l : Axis) :=
  s.N p*s.act p i (fun q => s.connection q j k l/s.N q)

/-- N² times the l-component of R(eᵢ,eⱼ)eₖ. -/
def riemann (i j k l : Axis) :=
  let Γ := s.connection p
  s.grad p i j k l - s.grad p j i k l + contract fun m =>
    Γ j k m * Γ i m l - Γ i k m * Γ j m l - s.comm p i j m * Γ m k l

theorem normal : s.direction p O = T := by
  simp [direction,dual,T,(s.Npos p).ne']

theorem horizontal : s.direction p B = s.transverse p := by
  simp [direction,dual,transverse,← div_eq_mul_inv,s.light p]

theorem inactive {i : Axis} (ht : i ≠ O) (hx : i ≠ B) (f : Scalar) : s.act p i f = 0 := by
  cases i <;> simp_all only [ne_eq,not_true_eq_false,act,direction,dual,Weaver.line,
    mul_zero,add_zero,deriv_const']

theorem row_eq {i j : Axis} (h : i ≠ j) (k : Axis) :
    s.row p i j k = Frame.change (s.rates p) 0 i (fun a => if j = a then 1 else 0) k := by
  rw [← funext (s.coframe p j),row]
  cases i with
  | O =>
    rw [act,s.normal]
    exact HasDerivAt.deriv (s.time_row p (s.dual p j)
      (by cases j <;> first | rfl | exact (h rfl).elim) k)
  | B =>
    rw [act,s.horizontal]
    exact HasDerivAt.deriv (s.space_row p (s.dual p j)
      (by cases j <;> first | rfl | exact (h rfl).elim) k)
  | _ => exact s.inactive p (by decide) (by decide) _

theorem bracket_eq (i j k : Axis) : s.comm p i j k = bracket (s.rates p) i j k := by
  by_cases h : i = j
  · subst j
    cases i <;> simp [comm,bracket]
  rw [comm,s.row_eq p (Ne.symm h),s.row_eq p h]
  cases i <;> cases j <;> cases k <;> simp [Frame.change,timeRow,spaceRow,bracket]

theorem connection_eq (i j k : Axis) : s.connection p i j k = gamma (s.rates p) i j k := by
  simp only [connection,s.bracket_eq,← koszul]
  exact mul_div_cancel_left₀ _ (by cases k <;> norm_num [Frame.sign])

theorem quotient {v : Point} {f : Scalar} {a b : ℝ}
    (hf : Along p v f (a+b*f p)) (hn : Along p v s.N (b*s.N p)) :
    s.N p * deriv (fun t => f (Weaver.line p v t)/s.N (Weaver.line p v t)) 0 = a := by
  have hl := s.Npos p
  have h := hf.div hn hl.ne'
  unfold Along at h
  rw [h.deriv]
  field_simp
  ring

theorem grad_eq (i j k l : Axis) : s.grad p i j k l = derivative (s.jet p) i j k l := by
  simp only [grad,s.connection_eq]
  cases i with
  | O =>
    rw [act,s.normal]
    exact s.quotient p (s.time_slope p j k l) (s.TN p)
  | B =>
    rw [act,s.horizontal]
    exact s.quotient p (s.side_slope p j k l) (s.XN p)
  | _ => rw [s.inactive p (by decide) (by decide),mul_zero]; rfl

theorem riemann_eq (i j k l : Axis) :
    s.riemann p i j k l = curvature (s.jet p) i j k l := by
  simp only [riemann,s.bracket_eq,s.grad_eq,s.connection_eq]
  rfl

theorem vacuum (i j : Axis) : (contract fun m => s.riemann p m i j m) = 0 := by
  simp only [s.riemann_eq,s.reading]
  exact (Endpoint.actual _).1 i j


end Model

end
end Tidal.Geometry
