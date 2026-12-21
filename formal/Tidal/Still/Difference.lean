import Tidal.Still.End

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
variable {C : ℝ}

theorem red_factor (hh : 1 ≤ C*red s x u) (v : ℝ) :
    |v/red s x u| ≤ C*|v| := by
  rw [abs_div,abs_of_pos (red_pos ..),div_le_iff₀ (red_pos ..)]
  linarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg v)]

theorem difference (hC : 0 < C) (hh : 1 ≤ C*red s x u)
    (hi : 1 ≤ C*red s y v) :
    |u/red s x u-v/red s y v| ≤ C*(|u-v|+C*|v| *(|x-y|+|u-v|)) := by
  have ha := red_pos s x u
  have hb := red_pos s y v
  rw [show u/red s x u-v/red s y v =
    (u-v-v/red s y v*(red s x u-red s y v))/red s x u by field_simp;ring]
  apply (red_factor hh _).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply (abs_sub ..).trans
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul (red_factor hi _) (red_change s x y u v)
    (abs_nonneg _) (mul_nonneg hC.le (abs_nonneg _)))

theorem difference_x (hC : 0 < C) (hh : 1 ≤ C*red s x u) (hi : 1 ≤ C*red s y v)
    (ht : o.a ≤ t) (hl : width o t ≤ 1) (hv : |v| ≤ 4*(o.R t/o.h t)) :
    |o.R t*(u/red s x u)-o.R t*(v/red s y v)| ≤
      C*o.R t*|u-v| + 4*C^2*cost o t*(|x-y|+|u-v|) := by
  have hr := o.rpos ht
  have he := mul_le_mul_of_nonneg_left hv hr.le
  have hp : o.R t*|v| ≤ 4*cost o t := by
    linarith only [he,squared ht hl,spend_le ht]
  rw [← mul_sub,abs_mul,abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left (difference hC hh hi) hr.le).trans
  linarith only [mul_le_mul_of_nonneg_right hp
    (mul_nonneg (sq_nonneg C) (add_nonneg (abs_nonneg (x-y)) (abs_nonneg (u-v))))]

end
end Tidal.Still
