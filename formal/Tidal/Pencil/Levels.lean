import Tidal.Pencil.Orientation

open Set Filter Topology Real
namespace Tidal.Pencil
noncomputable section
open Tidal.Residue
open scoped Classical

/-! Positions of both tests, including the threshold at q = 2. -/

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure Shape (q k a b : R) : Prop where
  ordered : 1 < q
  radius : 0 < k
  first : a = q*k
  second : b*q = k
  sum : a+b = 1

namespace Shape

variable {q k a b : R} (h : Shape q k a b)
include h

theorem positive : 0 < b :=
  pos_of_mul_pos_left (h.second.symm ▸ h.radius) (zero_lt_one.trans h.ordered).le

omit [IsStrictOrderedRing R] in
theorem product : a*b = k^2 := by
  rw [h.first,mul_comm,← mul_assoc,h.second,sq]

theorem gaps : b < k ∧ k < a := by
  constructor
  · exact (lt_mul_of_one_lt_right h.positive h.ordered).trans_eq h.second
  rw [h.first]
  exact lt_mul_of_one_lt_left h.radius h.ordered

theorem small : 0 < 1-2*k := by
  nlinarith only [sq_pos_of_pos (sub_pos.mpr (h.gaps.1.trans h.gaps.2)),
    h.product,congrArg (fun u => u^2) h.sum, h.radius]

theorem ratio : a/b = q^2 := by
  rw [div_eq_iff h.positive.ne',h.first,sq,mul_assoc,mul_comm q b,h.second]

theorem half : q^2 < 4 ↔ q < 2 := by
  have hp := h.ordered
  rw [show (4:R) = 2^2 by norm_num,sq_lt_sq₀ (by linarith) (by norm_num)]

theorem sizes : 0 < 4-2*a ∧ 0 < 4-2*b := by
  constructor <;> linarith only [h.sum,h.positive,h.radius,h.gaps.2]

theorem centers :
    0 < center a b a ∧ center a b a < k ∧ center a b a < center a b b := by
  have he := h.positive
  have hp := h.radius
  have hs := h.gaps.1.trans h.gaps.2
  unfold center
  rw [div_lt_iff₀ h.sizes.1,div_lt_div_iff₀ h.sizes.1 h.sizes.2]
  refine ⟨div_pos (by nlinarith [h.sum]) h.sizes.1,?_,?_⟩
  · have hb : 0 < a-(1-2*k) := by linarith [h.sum,h.gaps.1]
    linarith only [h.product,mul_pos h.small hb]
  have hu : 0 < 1-4*a*b := by
    nlinarith only [sq_pos_of_pos (sub_pos.mpr hs),congrArg (fun t => t^2) h.sum]
  linarith only [mul_pos hu (sub_pos.mpr hs)]

theorem end_era (hq : q < 2) : center a b b < k := by
  rw [center,div_lt_iff₀ h.sizes.2]
  have he : 0 < b-(1-2*k) := by linarith only [h.sum,h.first,mul_lt_mul_of_pos_right hq h.radius]
  linarith only [h.product,mul_pos h.small he]

theorem no_era (hq : 2 < q) : k < center a b b := by
  rw [center,lt_div_iff₀ h.sizes.2]
  have he : b-(1-2*k) < 0 := by linarith only [h.sum,h.first,mul_lt_mul_of_pos_right hq h.radius]
  linarith only [h.product,mul_neg_of_pos_of_neg h.small he]

theorem circle {z : Z R} (hz : ns z = k^2) : Circle a b z :=
  ⟨h.positive,h.gaps.1.trans h.gaps.2,h.sum,hz.trans h.product.symm⟩

end Shape

namespace Circle

variable {a b : R} {z : Z R} (h : Circle a b z)
include h

theorem tests :
    (y (mu a b z) = x (mu a b z) ↔ z.re = center a b a) ∧
    (y (mu a b z) = 1 ↔ z.re = center a b b) := by
  have ha : 0 < 4-2*a := by linarith [h.sum,h.pos]
  have hb : 0 < 4-2*b := by linarith [h.sum,h.pos_a]
  have hp := h.pos
  have hu := h.unit
  rw [h.short,h.third,center,center,length,eq_div_iff ha.ne',eq_div_iff hb.ne',
    div_eq_iff (by positivity),div_eq_iff (by positivity)]
  field_simp
  constructor <;> constructor <;> intro he <;> linarith only [he]

theorem signfactor :
    ∃ c > 0, (S (mu a b z)).im = c*z.im*(z.re-center a b a)*(center a b b-z.re) := by
  let m := mu a b z
  have hx := h.long
  have hy : 0 ≤ y m := ns_nonneg _
  have hh : 0 < x m := zero_lt_one.trans hx
  have hv : 0 < x m*y m+x m+y m := by positivity
  have ha : 0 < 4-2*a := by linarith [h.sum,h.pos]
  have hb : 0 < 4-2*b := by linarith [h.sum,h.pos_a]
  let B := b*(1-2*z.re)
  have hp := h.pos
  have hu := h.unit
  have hB : 0 < B := mul_pos hp hu
  have h1 : x m-y m = (4-2*a)/B*(z.re-center a b a) := by
    unfold m B
    rw [h.third,h.short,length,center]
    rw [div_mul_eq_mul_div,mul_sub (4-2*a),mul_div_cancel₀ _ ha.ne',eq_div_iff (mul_pos hp hu).ne',sub_mul,
      div_mul_cancel₀ _ (mul_pos hp hu).ne',← mul_assoc,div_mul_cancel₀ _ hp.ne']
    ring
  have h2 : y m-1 = (4-2*b)/B*(center a b b-z.re) := by
    unfold m B
    rw [h.short,length,center]
    rw [div_mul_eq_mul_div,mul_sub (4-2*b),mul_div_cancel₀ _ hb.ne',eq_div_iff (mul_pos hp hu).ne',sub_mul,
      div_mul_cancel₀ _ (mul_pos hp hu).ne']
    ring
  have h3 : m.im = z.im*((a-b)/B) := by unfold m B; rw [h.imag]; ring
  refine ⟨(27/4)*((a-b)/B)*((4-2*a)/B)*(x m-1)*((4-2*b)/B)*
    (x m*y m+x m+y m)/(d m)^3,?_,?_⟩
  · have hd : 0 < d m := den hx
    have ht : 0 < x m-1 := sub_pos.mpr hx
    have hg := sub_pos.mpr h.gap
    positivity
  rw [factor,h1,h2,h3]
  ring

end Circle

end
end Tidal.Pencil
