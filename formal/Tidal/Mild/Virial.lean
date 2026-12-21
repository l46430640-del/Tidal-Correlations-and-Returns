import Tidal.Mild.Coefficients

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mild
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u x L s κ : ℝ}

def virial (o : Orbit) (t : ℝ) :=
  A (span o t)*o.h t - B (span o t)*o.s t*o.p t -
    o.n t/2*((span o t)^2-D (span o t)*o.s t^2)

def production (L s p H n φ E J W : ℝ) :=
  ((4*slope L*H-n*L+3*n*s^2/(2*L^2))*n*p^2 + D L*s*n*p*J^2)/E +
  φ/4*(L^2-D L*s^2) - B L*p^2 + B L*W - A L/2*J^2

theorem coefficients (hl : 0 < L) :
    HasDerivAt A (4*slope L) L ∧ HasDerivAt B (D L) L ∧ HasDerivAt D (3/L^2) L := by
  have h := hasDerivAt_id' L
  have hh := h.log hl.ne'
  refine ⟨?_,?_,?_⟩
  · apply ((h.const_mul 2).mul (h.sub (hh.const_mul 4))).congr_deriv
    simp only [slope,Pi.sub_apply]
    field_simp
    ring
  · apply (h.sub (hh.const_mul 3)).congr_deriv
    unfold D
    ring
  apply (((hasDerivAt_const L (3:ℝ)).div h hl.ne').const_sub 1).congr_deriv
  ring

theorem derivative (ht : o.a ≤ t) (hl : 0 < span o t) :
    HasDerivAt (virial o) (production (span o t) (o.s t) (o.p t) (o.h t)
      (o.n t) (o.φ t) (o.e t) (o.j t) (o.s t*o.R t^2*sinh (o.s t)*cosh (o.s t))) t := by
  have h := span_rate ht
  have q := o.flow t ht
  obtain ⟨ha,hb,hd⟩ := coefficients hl
  have h₁ := ((ha.comp t h).mul (o.dh ht)).sub (((hb.comp t h).mul q.hs).mul q.hp)
  have h₂ := (q.hn.div_const 2).mul ((h.pow 2).sub ((hd.comp t h).mul (q.hs.pow 2)))
  apply (h₁.sub h₂).congr_deriv
  simp only [production,Function.comp_apply,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,
    Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have := wave_pos ht
  field_simp
  unfold Orbit.e
  ring

end
end Tidal.Mild
