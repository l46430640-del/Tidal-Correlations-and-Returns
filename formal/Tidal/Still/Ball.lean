import Tidal.Still.Unique
import Tidal.Liouville.Proper

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
def target (z : ℝ) : Plane := ![z,0]

theorem target_cont : Continuous target := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  exact continuous_const

structure Late (o : Orbit) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  time : o.a ≤ t
  width : Still.width o t ≤ 1
  size : scale o t ≤ 1

theorem is_late (o : Orbit) : ∀ᶠ t in atTop, Late o t := by
  have hu := (vanishes_R o).add o.h_zero
  rw [add_zero] at hu
  filter_upwards [late o,hu.eventually_le_const zero_lt_one,eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop o.a] with t hl hh ht hx
  refine ⟨ht,hx,hl,?_⟩
  have hr := o.rpos hx
  have he : √(o.φ t) ≤ 1 := (phi_le hx).trans (by linarith only [hh,hr])
  have ha : √(cosh (o.s t)) ≤ cosh (o.s t) :=
    sqrt_le_iff.mpr ⟨(cosh_pos _).le,by nlinarith only [one_le_cosh (o.s t)]⟩
  exact (mul_le_mul (mul_le_of_le_one_right hr.le he) ha
    (sqrt_nonneg _) hr.le).trans ((C_upper hx).trans hh)

theorem nearby (hl : Late o t) (hh : |p t 0-z| ≤ 256*width o t)
    (hu : |vertical o p t| ≤ 4*(o.R t/o.h t)) :
    dist (p t) (target z) ≤ 256*width o t := by
  have hw := positive hl.time
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · exact hh
  change ‖p t 1-(0:ℝ)‖ ≤ _
  rw [sub_zero,Real.norm_eq_abs]
  have he := (scaled hl.time).mp hu
  unfold Mild.barrier at he
  linarith only [he,wide hl.time,hw,
    mul_le_of_le_one_right (div_pos (o.rpos hl.time) (o.hpos hl.time)).le hl.size]

end
end Tidal.Still
