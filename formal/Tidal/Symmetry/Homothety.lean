import Tidal.Symmetry.Units

open Set Filter Topology Real
namespace Tidal.Symmetry
noncomputable section
open Tidal.Frame Tidal.Vacuum Tidal.Weaver
open Axis
open scoped ContDiff Classical

/-! Curvature in arbitrary twist units. The matrix relating the two
coframes at any two points is independent of K. Differentiating this
one identity gives all the structure constants. -/

variable {g : Weaver.Metric} {K : ℝ} {p : Point}

def coefficients (g : Weaver.Metric) (K : ℝ) (p : Point) :=
  form (g.w p) (g.u p) (g.y p) (g.z p) (K*g.D p)

def gradient (g : Weaver.Metric) (K : ℝ) (p : Point) (i j k l : Axis) :=
  N g p * D g p i (fun q => gamma (coefficients g K q) j k l/N g q)

def tensor (g : Weaver.Metric) (K : ℝ) (p : Point) (i j k l : Axis) :=
  let Γ := gamma (coefficients g K p)
  (gradient g K p i j k l - gradient g K p j i k l + contract fun m =>
    Γ j k m * Γ i m l - Γ i k m * Γ j m l - comm g p i j m * Γ m k l)/(N g p)^2

variable (g) (hk : 0 < K)
include hk

theorem relative (p q : Point) (i j : Axis) :
    eval (withTwist g K) q (dual (withTwist g K) p i) j = eval g q (dual g p i) j := by
  have hd (p) : Bx (withTwist g K) p = Bx g p/K := by
    rw [Bx,lapse g hk,Bx,div_right_comm]
    rfl
  have ha (p) : Vacuum.U (withTwist g K) p = Vacuum.U g p := rfl
  have hb (p) : Vacuum.V (withTwist g K) p = Vacuum.V g p := rfl
  cases i <;> cases j <;> simp only [eval,Vacuum.dual,lapse g hk,hd,ha,hb]
  all_goals try simp only [withTwist,mul_zero,add_zero]
  all_goals field_simp

theorem structure_constants (p : Point) (i j k : Axis) :
    comm (withTwist g K) p i j k = comm g p i j k := by
  simp only [Vacuum.comm,Vacuum.row,relative g hk]
  rfl

theorem unchanged (p : Point) : coefficients (withTwist g K) K p = rates g p := by
  rw [coefficients,twist_rate g hk]
  rfl

theorem gradient_eq (p : Point) (i j k l : Axis) :
    gradient (withTwist g K) K p i j k l = grad g p i j k l := by
  have h : ∀ q, gamma (coefficients (withTwist g K) K q) j k l/N (withTwist g K) q =
      K*(gamma (rates g q) j k l/N g q) := by
    intro q
    rw [unchanged g hk,lapse g hk,div_div_eq_mul_div]
    ring
  have d (f : Scalar) : D (withTwist g K) p i (fun q => K*f q) = K*D g p i f := by
    cases i <;> simp only [D,deriv_const_mul_field,mul_zero]
    rfl
  rw [gradient,grad,lapse g hk]
  simp only [h,d]
  field_simp

variable {g}

theorem levi_civita (s : Cylinder g) (hp : 0 < p.1) (i j k : Axis) :
    let w := withTwist g K
    2*Frame.sign k*gamma (coefficients w K p) i j k =
      Frame.sign k*comm w p i j k - Frame.sign i*comm w p j k i + Frame.sign j*comm w p k i j := by
  simp only [structure_constants g hk,unchanged g hk,Vacuum.connection s hp]

theorem dilation (s : Cylinder g) (hp : 0 < p.1) (i j k l : Axis) :
    tensor (withTwist g K) K p i j k l = K^2*curvature (jet g p) i j k l/(N g p)^2 := by
  simp only [tensor,structure_constants g hk,unchanged g hk,gradient_eq g hk,lapse g hk,
    ← riemann_eq s hp,Vacuum.riemann,div_pow]
  rw [div_div_eq_mul_div,mul_comm]

theorem vacuum (s : Cylinder g) (hp : 0 < p.1) (i j : Axis) :
    (contract fun a => tensor (withTwist g K) K p a i j a) = 0 := by
  have he : (contract fun a => curvature (jet g p) a i j a) = 0 := Vacuum.vacuum g p i j
  simp only [contract,dilation hk s hp,← add_div,← mul_add]
  change K^2 * contract (fun a => curvature (jet g p) a i j a) / _ = _
  rw [he,mul_zero,zero_div]

end
end Tidal.Symmetry
