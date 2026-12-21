import Tidal.LongWave.Draw
import Tidal.Reduced.Light

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongWave
noncomputable section
open scoped NNReal

open Real Turn Flux
open scoped ENNReal
variable {C L a b t v u s d h r q T : ℝ} {o : Orbit} {x : State} {K : Set State}
  {i k m : ℕ}
variable {δ : ℝ} {y z : State}

theorem angle (hz : o.s o.a = 0) (hc : o.h o.a ≤ C) (ht : o.a ≤ t) :
    |o.s t| ≤ C*(t-o.a) := by
  have h₀ (s) (hs : o.a ≤ s) : |o.p s| ≤ C :=
    (o.p_lt hs).le.trans ((o.h_le le_rfl hs).trans hc)
  have hm := deriv_compare (f := o.s) (g := fun u => C*u) ht fun u hu =>
    ⟨_,_,(o.flow u hu.1).hs,(hasDerivAt_id' u).const_mul C,
      by simpa using (abs_le.mp (h₀ _ hu.1)).2⟩
  have hn := deriv_compare (f := fun u => -C*u) (g := o.s) ht fun u hu =>
    ⟨_,_,(hasDerivAt_id' u).const_mul (-C),(o.flow u hu.1).hs,
      by simpa using (abs_le.mp (h₀ _ hu.1)).1⟩
  rw [abs_le]
  constructor <;> linarith

theorem force (hz : o.s o.a = 0) (hc : o.h o.a ≤ C) (ht : o.a ≤ t)
    (he : C*(t-o.a) ≤ o.T o.a/2) :
    |-(o.R t)^2*sinh (o.s t)*cosh (o.s t)| ≤ exp (-o.T o.a) := by
  have hs := (angle hz hc ht).trans he
  have hu := exp_le_exp.mpr hs
  have hl : |sinh (o.s t)| ≤ exp (o.T o.a/2) := by
    apply le_trans _ hu
    rw [abs_sinh,← cosh_add_sinh]
    exact le_add_of_nonneg_left (cosh_pos _).le
  have hv : |cosh (o.s t)| ≤ exp (o.T o.a/2) := by
    apply le_trans _ hu
    rw [abs_of_pos (cosh_pos _),← cosh_add_sinh,cosh_abs]
    exact le_add_of_nonneg_right (sinh_nonneg_iff.mpr (abs_nonneg _))
  have hr := (o.R_le le_rfl ht).trans_eq (o.area_eq le_rfl).symm
  simp only [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (o.R t))]
  apply le_trans (b := exp (-o.T o.a)^2*exp (o.T o.a/2)*exp (o.T o.a/2))
  · have := o.rpos ht
    gcongr
  rw [sq,← exp_add,← exp_add,← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem lower (hz : o.s o.a = 0) (hc : o.h o.a ≤ C) (ht : o.a ≤ t)
    (he : C*(t-o.a) ≤ o.T o.a/2) :
    o.p o.a-exp (-o.T o.a)*(t-o.a) ≤ o.p t := by
  have hh := (o.hpos le_rfl).trans_le hc
  have hx := deriv_compare (f := fun u => -exp (-o.T o.a)*u) (g := o.p) ht (by
    intro s hs
    refine ⟨_,_,(hasDerivAt_id' s).const_mul _,(o.flow _ hs.1).hp,?_⟩
    rw [mul_one]
    exact (abs_le.mp (force hz hc hs.1 ((mul_le_mul_of_nonneg_left
      (sub_le_sub_right hs.2 _) hh.le).trans he))).1)
  linarith

end
end Tidal.LongWave
