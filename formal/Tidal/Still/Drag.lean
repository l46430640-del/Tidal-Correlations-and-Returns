import Tidal.Still.Late

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
theorem drag (ht : o.a ≤ t) :
    2*growth o t + (o.h t-o.n t) ≤ gain o t := by
  have hh := o.npos ht
  have he := active ht
  have hp : o.p t*tanh (o.s t) ≤ |o.p t| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_tanh _).le)
  have hl : o.e t/(4*o.n t) ≤ o.h t-o.n t := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [o.constraint ht,o.φpos ht]
  have hi : |o.p t| ≤ o.e t/(4*o.n t) + gain o t := by
    unfold gain
    field_simp
    have hu := sq_nonneg (o.e t-2*o.n t*|o.p t|)
    simp only [sub_sq,mul_pow,sq_abs] at hu
    linarith only [hu]
  unfold growth
  linarith only [hi,hl,hp]

theorem mixed (ht : o.a ≤ t) (hl : width o t ≤ 1) (x u : ℝ) :
    2*o.R t*|x*u| ≤ (o.h t-o.n t)*u^2 + cost o t*(x^2+u^2) := by
  let w := o.R t/o.h t
  have hh := o.hpos ht
  have hn := o.npos ht
  have hr := o.rpos ht
  have hw : 0 < w := div_pos hr hh
  have hw' : w * o.h t = o.R t := div_mul_cancel₀ _ hh.ne'
  have hw'' : (o.h t-o.n t)*w^2 ≤ o.R t*w := by
    rw [← hw']
    linarith only [mul_nonneg hn.le (sq_nonneg w)]
  have ha := mul_nonneg (sub_nonneg.mpr (o.n_lt ht).le) (sq_nonneg (|u|-w*|x|))
  have hb := mul_nonneg (mul_pos hn hw).le (sq_nonneg (|u|-|x|))
  simp only [sub_sq,mul_pow,sq_abs] at ha hb
  rw [abs_mul]
  have hc : o.R t*w ≤ spend o t := squared ht hl
  change _ ≤ _ + (spend o t + o.n t*w)*_
  linarith only [ha,hb,congrArg (fun v => v*|x| *|u|) hw',
    mul_le_mul_of_nonneg_right (hw''.trans hc) (sq_nonneg x),
    mul_nonneg (spend_pos ht).le (sq_nonneg u)]

end
end Tidal.Still
