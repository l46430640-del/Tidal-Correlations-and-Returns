import Tidal.Kinetic.Oscillation
import Tidal.Kinetic.Estimate

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

variable {ε : ℝ}

namespace Trial

theorem kinetic (h : Trial o ε) (ht : t ∈ Icc (0:ℝ) 4) :
    o.p t^2 ≤ ε^2*cos t^2+88*ε^3 := by
  have hp := h.pos
  have hh : |o.p t+ε*cos t| ≤ 2*ε := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos hp,two_mul]
    exact add_le_add (h.bounds ht.1).2.2.2.1 (mul_le_of_le_one_right hp.le (abs_cos_le_one _))
  have hv := mul_le_mul (h.harmonic ht) hh (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hv
  linarith only [hv,le_abs_self ((o.p t-ε*cos t)*(o.p t+ε*cos t))]

theorem lower (h : Trial o ε) (ht : t ∈ Icc (0:ℝ) 4) :
    ε^3-16*ε^4 ≤ o.n t*o.e t := by
  obtain ⟨_,hn,hr,he⟩ := h.control ht
  have hp := h.pos
  have hh : ε^2-8*ε^3 ≤ o.e t := by
    linarith only [he,mul_le_mul_of_nonneg_left hr (sq_nonneg ε)]
  have hv : 0 ≤ o.e t := (positive (h.domain ht.1)).le
  have hu := mul_le_mul_of_nonneg_right hn hv
  linarith only [hu,mul_le_mul_of_nonneg_left hh hp.le,
    mul_le_mul_of_nonneg_left (h.energy ht.1) (sq_nonneg ε)]

theorem area_error (h : Trial o ε) (he : 16*ε ≤ 1) (ht : t ∈ Icc (0:ℝ) 4) :
    0 ≤ o.p t^2/o.R t^2-o.p t^2 ∧ o.p t^2/o.R t^2-o.p t^2 ≤ 16*ε^3 := by
  have hp := h.pos
  have hr := o.rpos (h.domain ht.1)
  have hs := (h.control ht).2.2.1
  have hu := (h.bounds ht.1).1
  have hh : o.p t^2 ≤ ε^2 := (le_add_of_nonneg_right (sq_nonneg _)).trans (h.energy ht.1)
  rw [sub_nonneg,le_div_iff₀ (by positivity),sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  refine ⟨mul_le_of_le_one_right (sq_nonneg _) (by nlinarith),?_⟩
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (o.p t)),
    mul_le_mul_of_nonneg_left hh hp.le,mul_le_mul_of_nonneg_left
      (show 1/2 ≤ o.R t^2 by linarith) (show 0 ≤ ε^3 by positivity)]

theorem upper (h : Trial o ε) (he : 16*ε ≤ 1) (ht : t ∈ Icc (0:ℝ) 4)
    (hc : 0 ≤ c) {b : ℝ} (hb : b ≤ 1) :
    o.n t*(o.p t^2-c*o.e t+b*(o.p t^2/o.R t^2-o.p t^2)) ≤
      ε^3*(cos t^2-c+(104+16*c)*ε) := by
  have hp := h.pos
  obtain ⟨hl,hu⟩ := h.area_error he ht
  have hn := (h.bounds ht.1).2.1
  have hx := (o.npos (h.domain ht.1)).le
  have hi := mul_le_mul_of_nonneg_left (h.lower ht) hc
  linarith only [hi,mul_le_mul hn (h.kinetic ht) (sq_nonneg _) hp.le,
    mul_le_mul hn hu hl hp.le,mul_le_mul_of_nonneg_right hb (mul_nonneg hx hl)]

end Trial

end
end Tidal.Kinetic
