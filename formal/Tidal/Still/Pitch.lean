import Tidal.Still.Width

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
def pitch (o : Orbit) (t : ℝ) := o.p t*tanh (o.s t)
def slope (o : Orbit) (t : ℝ) := pitch o t/o.h t

theorem pitch_le (ht : o.a ≤ t) : |pitch o t| ≤ o.h t := by
  rw [pitch,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_tanh _).le).trans (o.p_lt ht).le

theorem unit (ht : o.a ≤ t) : |slope o t| ≤ 1 := by
  rw [slope,abs_div,abs_of_pos (o.hpos ht)]
  exact (div_le_one (o.hpos ht)).mpr (pitch_le ht)

theorem dpitch (ht : o.a ≤ t) :
    HasDerivAt (pitch o) (-o.j t^2+o.p t^2/cosh (o.s t)^2) t := by
  have hh := cosh_pos (o.s t)
  have hs := (o.flow _ ht).hs
  have hd : HasDerivAt (fun x => tanh (o.s x)) (o.p t/cosh (o.s t)^2) t := by
    simp_rw [tanh_eq_sinh_div_cosh]
    refine (hs.sinh.div hs.cosh hh.ne').congr_deriv ?_
    field_simp
    linarith only [congrArg (fun v => o.p t*v) (cosh_sq_sub_sinh_sq (o.s t))]
  refine ((o.flow _ ht).hp.mul hd).congr_deriv ?_
  rw [tanh_eq_sinh_div_cosh,Orbit.j]
  field_simp

theorem dslope (ht : o.a ≤ t) :
    ∃ v, HasDerivAt (slope o) v t ∧ v ≤ (o.p t^2-o.j t^2/2)/o.h t := by
  have hh := o.hpos ht
  have hc := cosh_pos (o.s t)
  refine ⟨_,(dpitch ht).div (o.dh ht) hh.ne',?_⟩
  have h1 : o.p t^2/cosh (o.s t)^2 ≤ o.p t^2 :=
    div_le_self (sq_nonneg _) (one_le_pow₀ (one_le_cosh _))
  have h2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (pitch_le ht)) (sq_nonneg (o.j t))
  rw [div_le_div_iff₀ (by positivity) hh]
  apply le_of_mul_le_mul_right _ hh
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ o.h t^3 by positivity),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (o.h t))]

end
end Tidal.Still
