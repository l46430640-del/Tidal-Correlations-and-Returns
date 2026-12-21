import Tidal.Kinetic.Trial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

variable {ε : ℝ}

def stiffness (o : Orbit) (t : ℝ) := o.R t*cosh (o.s t)

theorem harmonic_eq (ht : o.a ≤ t) :
    HasDerivAt o.p (-stiffness o t*o.j t) t ∧
    HasDerivAt o.j (stiffness o t*o.p t-o.n t*o.j t) t := by
  have hd := o.flow _ ht
  refine ⟨hd.hp.congr_deriv ?_,(hd.hR.mul hd.hs.sinh).congr_deriv ?_⟩ <;>
    simp only [stiffness,Orbit.j] <;> ring

namespace Trial

theorem control (h : Trial o ε) (ht : t ∈ Icc (0:ℝ) 4) :
    1-4*ε ≤ o.R t ∧ ε-8*ε^2 ≤ o.n t ∧ 1-8*ε ≤ o.R t^2 ∧
      ε^2*o.R t^2 ≤ o.e t := by
  have hp := h.pos
  have hr : 1-4*ε ≤ o.R t := by
    have hd := deriv_compare (f := fun u => -ε*u) (g := o.R) ht.1 (by
      intro u hu
      have H := h.domain hu.1
      obtain ⟨hr,hn,_⟩ := h.bounds hu.1
      exact ⟨_,_,(hasDerivAt_id' _).const_mul _,(o.flow _ H).hR,by
        linarith only [mul_le_mul hn hr (o.rpos H).le hp.le]⟩)
    rw [h.area] at hd
    linarith only [hd,mul_le_mul_of_nonneg_left ht.2 hp.le]
  refine ⟨hr,?_,by linarith only [hr,sq_nonneg (o.R t-1)],?_⟩
  · have hd := deriv_compare (f := fun u => -(2*ε^2)*u) (g := o.n) ht.1 (by
      intro u hu
      exact ⟨_,_,(hasDerivAt_id' _).const_mul _,(o.flow _ (h.domain hu.1)).hn,by
        linarith only [(h.bounds hu.1).2.2.1]⟩)
    rw [h.lapse] at hd
    linarith only [hd,mul_le_mul_of_nonneg_left ht.2 (sq_nonneg ε)]
  · have hh := o.amp_le h.init.le ht.1
    rw [Orbit.amp,h.start.1,h.area,one_pow,div_one,Orbit.amp] at hh
    exact (le_div_iff₀ (sq_pos_of_pos (o.rpos (h.domain ht.1)))).mp hh

theorem close (h : Trial o ε) (ht : t ∈ Icc (0:ℝ) 4) :
    |stiffness o t-1| ≤ 5*ε := by
  have hr := o.rpos (h.domain ht.1)
  have hh : o.R t ≤ stiffness o t := le_mul_of_one_le_right hr.le (one_le_cosh _)
  have he : stiffness o t^2 = o.R t^2+o.j t^2 := by
    rw [stiffness,mul_pow,cosh_sq,Orbit.j,mul_pow]
    ring
  obtain ⟨hu,_,_,_,hj⟩ := h.bounds ht.1
  have hp := h.pos
  rw [abs_le]
  constructor
  · linarith only [hh,(h.control ht).1,hp]
  · nlinarith only [he,pow_le_pow_left₀ hr.le hu 2,pow_le_pow_left₀ (abs_nonneg _) hj 2,
      sq_abs (o.j t),hp,sq_nonneg ε]

end Trial

end
end Tidal.Kinetic
