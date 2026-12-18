import Tidal.Pencil.Circle

open Set Filter Topology Real
namespace Tidal.Pencil
noncomputable section
open Tidal.Residue
open scoped Classical

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

namespace Circle
variable {a b : R} {z : Z R} (h : Circle a b z)
include h

theorem reduction (u : Z R) (hu : u ≠ 0) :
    let v := u*(z-cx b)
    let w := u*(z-cx a)
    pair v w ≠ 0 ∧ index (pair v w) (prod v w) = S (mu a b z) := by
  have he : u*(z-cx a) = mu a b z*(u*(z-cx b)) := by rw [mul_left_comm,mu,div_mul_cancel₀ _ h.base]
  dsimp only
  rw [he]
  exact normalize (mul_ne_zero hu h.base) (regular h.long)

theorem differentiate (u : Z R) (l : R) :
    let v := u*(z-cx b)
    let p := u*(-ii R*cx l*z)
    let k := (a-b)*l/(1-2*z.re)
    p = mu a b z*p+ii R*cx k*mu a b z*v := by
  dsimp only
  have hh : cx (1-2*z.re) ≠ 0 := (map_ne_zero _).mpr h.unit.ne'
  have hc : cx (1-2*z.re) = -cx (2*z.re-1) := by rw [← map_neg,neg_sub]
  rw [mu,map_div₀,map_mul,map_sub,hc]
  rw [hc] at hh
  have hb := h.base
  have hz : cx (2*z.re-1) ≠ 0 := neg_ne_zero.mp hh
  field_simp
  linear_combination u * ii R * cx l * (cx a-cx b) * h.conic

theorem orientation (u : Z R) (hu : u ≠ 0) (l : R) (hl : 0 < l*z.im) :
    let v := u*(z-cx b)
    let w := u*(z-cx a)
    let p := u*(-ii R*cx l*z)
    let r := rate (pair v w) (prod v w) (dpair v w p p) (dprod v w p p)
    (y (mu a b z) = x (mu a b z) → 0 < z.im*r.im) ∧
    (y (mu a b z) = 1 → z.im*r.im < 0) := by
  have hz : z.im ≠ 0 := right_ne_zero_of_mul hl.ne'
  let k := (a-b)*l/(1-2*z.re)
  have he : 0 < k*z.im := by
    rw [show k*z.im = (a-b)*(l*z.im)/(1-2*z.re) by unfold k; ring]
    exact div_pos (mul_pos (sub_pos.mpr h.gap) hl) h.unit
  have eq : u*(z-cx a) = mu a b z*(u*(z-cx b)) := by rw [mul_left_comm,mu,div_mul_cancel₀ _ h.base]
  have ht := tangent_sign (b := k) (mul_ne_zero hu h.base) eq (h.differentiate u l) h.long
    (h.imag_ne hz) (left_ne_zero_of_mul he.ne')
  dsimp only at ht ⊢
  constructor
  · intro hy
    apply pos_of_mul_pos_left _ (sq_nonneg k)
    linarith only [mul_pos he (ht.1 hy)]
  intro hy
  apply neg_of_mul_neg_left _ (sq_nonneg k)
  linarith only [mul_neg_of_pos_of_neg he (ht.2 hy)]

theorem minus (hz : z.im ≠ 0) :
    0 < (mu a b z).im*z.im := by
  rw [h.imag,div_mul_eq_mul_div,mul_right_comm,← sq]
  exact div_pos (mul_pos (sq_pos_of_ne_zero hz) (sub_pos.mpr h.gap)) (mul_pos h.pos h.unit)

end Circle

end
end Tidal.Pencil
