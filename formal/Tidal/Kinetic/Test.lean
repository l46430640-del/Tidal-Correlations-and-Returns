import Tidal.Kinetic.Deviation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

variable {ε : ℝ}

def bound (ε c t : ℝ) :=
  ε^3 * (sin t*cos t/2+(1/2-c+(104+16*c)*ε)*t)

theorem dbound (ε c t : ℝ) :
    HasDerivAt (bound ε c) (ε^3*(cos t^2-c+(104+16*c)*ε)) t := by
  have hd := ((((hasDerivAt_sin t).mul (hasDerivAt_cos t)).div_const 2).add
    ((hasDerivAt_id' t).const_mul (1/2-c+(104+16*c)*ε))).const_mul (ε^3)
  apply hd.congr_deriv
  linarith only [congrArg (ε^3 * ·) (sin_sq_add_cos_sq t)]

def last (q : ℝ) := arccos (-q)

theorem Critical.interval (h : Critical q) :
    last q ∈ Ioc (0:ℝ) 4 := ⟨arccos_pos.mpr h.neg.2,(arccos_le_pi _).trans pi_lt_four.le⟩

theorem Critical.oscillation (h : Critical q) :
    sin (last q)*cos (last q)/2+(1/2-q^2)*last q = 0 := by
  rw [last,sin_arccos,cos_arccos h.neg.1.le h.neg.2.le,neg_sq]
  have he := h.equ
  unfold root at he
  linarith only [he]

theorem Critical.bad (h : Critical q) (he : 0 < ε)
    (hc : (104+16*c)*ε < c-q^2) :
    bound ε c (last q) < bound ε c 0 := by
  have ht := h.interval.1
  rw [bound,bound,sin_zero,zero_mul,mul_zero,add_zero,zero_div,mul_zero]
  apply mul_neg_of_pos_of_neg (by positivity)
  linarith only [h.oscillation,mul_lt_mul_of_pos_right hc ht]

theorem Critical.violate (h : Critical q) (he : 0 < ε)
    (hc : (104+16*c)*ε < c-q^2) {F : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) (last q), ∃ z, HasDerivAt F z t ∧
      z ≤ ε^3*(cos t^2-c+(104+16*c)*ε)) :
    F (last q) < F 0 := by
  have hl := deriv_compare (f := F) (g := bound ε c) h.interval.1.le (by
    intro t ht
    obtain ⟨z,hz,hu⟩ := hf t ht
    exact ⟨z,_,hz,dbound ..,hu⟩)
  linarith only [hl,h.bad he hc]

end
end Tidal.Kinetic
