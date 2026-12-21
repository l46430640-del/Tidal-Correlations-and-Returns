import Tidal.Still.Drag

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
variable {C b : ℝ}

def multiplier (C : ℝ) := 1+34*C^2

theorem cross (ht : o.a ≤ t) (hl : width o t ≤ 1) (hC : 0 < C) (x u : ℝ) :
    2*o.R t*(3*C*(|x|+|u|))*|u| + 8*C^2*cost o t*(|x|+|u|)^2 ≤
      (o.h t-o.n t)*u^2 + multiplier C*cost o t*(x^2+u^2) := by
  have ha : (|x|+|u|)^2 ≤ 2*(x^2+u^2) := by
    linarith only [sq_nonneg (|x|-|u|),sq_abs x,sq_abs u]
  have hu := mixed ht hl (3*C*(|x|+|u|)) u
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 3*C*(|x|+|u|) by positivity)] at hu
  have hc := cost_pos ht
  unfold multiplier
  linarith only [hu,mul_le_mul_of_nonneg_left ha (mul_nonneg (sq_nonneg C) hc.le),
    mul_nonneg hc.le (sq_nonneg x)]

theorem compare (ht : o.a ≤ t) (hl : width o t ≤ 1) (hC : 0 < C)
    (hx : |b| ≤ C*o.R t*|u| + 4*C^2*cost o t*(|x|+|u|))
    (hy : |v| ≤ 2*C*(|x|+|u|)) :
    -(gain o t+multiplier C*cost o t)*(x^2+u^2) ≤
      2*x*b+2*u*(-o.R t*v-growth o t*u) := by
  have h1 : -(2*|x| * (C*o.R t*|u|+4*C^2*cost o t*(|x|+|u|))) ≤ 2*x*b := by
    apply le_trans _ (neg_abs_le _)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hx (by positivity))
  have hr := o.rpos ht
  have h2 : -(2*|u| *o.R t*(2*C*(|x|+|u|))) ≤ 2*u*(-o.R t*v) := by
    apply le_trans _ (neg_abs_le _)
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos hr,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_left hy (mul_nonneg (abs_nonneg u) hr.le)]
  have hc := cost_pos ht
  linarith only [h1,h2,cross ht hl hC x u,
    mul_le_mul_of_nonneg_right (drag ht) (sq_nonneg u),mul_nonneg (gain_nonneg ht) (sq_nonneg x),
    show 0 ≤ C*o.R t*|u|^2 by positivity,
    show 0 ≤ C^2*cost o t*(|x|+|u|)*|u| by positivity]

end
end Tidal.Still
