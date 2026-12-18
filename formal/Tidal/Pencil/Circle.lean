import Tidal.Pencil.Differential

open Set Filter Topology Real
namespace Tidal.Pencil
noncomputable section
open Tidal.Residue
open scoped Classical

/-! A pulse is specified by its two positive Kasner weights
and a point on the circle of radius sqrt(a*b). -/

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure Circle (a b : R) (z : Z R) : Prop where
  pos : 0 < b
  gap : b < a
  sum : a+b = 1
  radial : ns z = a*b

def mu (a b : R) (z : Z R) := (z-cx a)/(z-cx b)
def length (a b y : R) := (1+4*a*b-4*y)/(b*(1-2*y))
def center (a b c : R) := (1+4*a*b-c)/(4-2*c)

namespace Circle
variable {a b : R} {z : Z R} (h : Circle a b z)
include h

omit [IsStrictOrderedRing R] in
theorem pos_a : 0 < a := h.pos.trans h.gap

theorem unit : 0 < 1-2*z.re := by
  have hr := h.radial
  rw [ns_eq] at hr
  nlinarith only [hr,sq_pos_of_pos (sub_pos.mpr h.gap),sq_nonneg z.im,sq_nonneg (1-2*z.re),
    congrArg (fun t => t^2) h.sum]

theorem radius : z ≠ 0 := ns_pos.mp (h.radial.symm ▸ mul_pos h.pos_a h.pos)

theorem z_b : ns (z-cx b) = b*(1-2*z.re) := by
  have hr := h.radial
  rw [ns_eq] at hr
  simp only [ns_eq,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,cx,
    QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im]
  linarith only [hr,congrArg (fun t => t*b) h.sum]

theorem z_a : ns (z-cx a) = a*(1-2*z.re) := by
  have hr := h.radial
  rw [ns_eq] at hr
  simp only [ns_eq,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,cx,
    QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im]
  linarith only [hr,congrArg (fun t => t*a) h.sum]

theorem base : z-cx b ≠ 0 := ns_pos.mp (h.z_b.symm ▸ mul_pos h.pos h.unit)

theorem third : x (mu a b z) = a/b := by
  have he : mu a b z*(z-cx b) = z-cx a := div_mul_cancel₀ _ h.base
  apply (eq_div_iff h.pos.ne').mpr
  apply mul_right_cancel₀ h.unit.ne'
  have hx := congrArg ns he
  rw [map_mul,h.z_b,h.z_a] at hx
  exact (mul_assoc ..).trans hx

theorem long : 1 < x (mu a b z) := h.third.symm ▸ (one_lt_div h.pos).mpr h.gap

theorem short : y (mu a b z) = length a b z.re := by
  have he : (1+mu a b z)*(z-cx b) = 2*z-1 := by
    rw [add_mul,mu,div_mul_cancel₀ _ h.base]
    have hs : cx a+cx b = 1 := by rw [← map_add,h.sum,map_one]
    linear_combination -hs
  apply (eq_div_iff (mul_pos h.pos h.unit).ne').mpr
  rw [← h.z_b,y,← map_mul,he]
  have hr := h.radial
  rw [ns_eq] at hr
  simp only [ns_eq,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat,
    QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  linarith only [hr]

theorem imag : (mu a b z).im = z.im*(a-b)/(b*(1-2*z.re)) := by
  rw [mu,im_div,h.z_b]
  simp only [QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,cx,
    QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im]
  ring

theorem imag_ne (hz : z.im ≠ 0) : (mu a b z).im ≠ 0 := by
  rw [h.imag]
  exact div_ne_zero (mul_ne_zero hz (sub_pos.mpr h.gap).ne') (mul_pos h.pos h.unit).ne'

theorem conic : (z-cx a)*(z-cx b) = z*cx (2*z.re-1) := by
  have hr := h.radial
  rw [ns_eq] at hr
  ext <;> simp only [cx,QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub]
  · linarith only [hr,congrArg (fun t => t*z.re) h.sum]
  linarith only [congrArg (fun t => t*z.im) h.sum]

end Circle

end
end Tidal.Pencil
