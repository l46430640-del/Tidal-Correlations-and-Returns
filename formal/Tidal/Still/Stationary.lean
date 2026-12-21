import Tidal.Still.End
import Tidal.Still.Polar
import Tidal.Still.Monotone

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
theorem polar_bound (hp : Flight o a p) (hp' : Tendsto p atTop (𝓝 q))
    (hm : a.m = 0) (hk : a.k = 0) (hz : q 1 = 0) :
    ∀ᶠ t in atTop, 0 ≤ polarError o p (q 0) t ∧
      polarError o p (q 0) t ≤ 65552*width o t^2 := by
  filter_upwards [late o,eventually_ge_atTop (0:ℝ)] with t hl ht
  have hi := angle hp hm hk hp' hz ht hl
  have hu := (rest hp hm hk hp' hz ht).trans
    (mul_le_mul_of_nonneg_left (wide (hp.zero.le.trans ht)) (by norm_num))
  obtain ⟨ha,hb⟩ := loss_bounds (p t 0-q 0) (vertical o p t)
  refine ⟨(sq_nonneg _).trans ha,hb.trans ?_⟩
  linarith only [sq_le_sq.mpr (hi.trans (le_abs_self _)),sq_le_sq.mpr (hu.trans (le_abs_self _))]

theorem stationary (hp : Flight o a p) (hp' : Tendsto p atTop (𝓝 q))
    (hm : a.m = 0) (hk : a.k = 0) (hz : q 1 = 0) (hq : sin (q 0) = 0) :
    ∀ᶠ t in atTop, p t 0 = q 0 ∧ p t 1 = 0 := by
  have hd := (tendsto_pi_nhds.mp hp' 0).sub_const (q 0)
  rw [sub_self] at hd
  have hπ : 0 < π/2 := half_pos Real.pi_pos
  have hi := hd.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hπ) hπ)
  have he : ∀ᶠ t in atTop, polarError o p (q 0) t ≤ 0 := by
    apply rigid (K := 2) (by norm_num) (polar_bound hp hp' hm hk hz)
    filter_upwards [late o,hi,eventually_ge_atTop (0:ℝ)] with t hl hc ht
    exact polar hp hm hk hq ht (cos_pos_of_mem_Ioo hc).le hl
  filter_upwards [he,hi,eventually_ge_atTop (0:ℝ)] with t hl hc ht
  have hx := (loss_bounds (p t 0-q 0) (vertical o p t)).1.trans hl
  have hu : vertical o p t = 0 := by nlinarith
  have hy := hp.zero.le.trans ht
  refine ⟨?_,(div_eq_zero_iff.mp hu).resolve_right (scale_pos hy).ne'⟩
  unfold polarError loss at hl
  rw [hu] at hl
  obtain ⟨hi,hj⟩ := hc
  change -(π/2) < p t 0-q 0 at hi
  change p t 0-q 0 < π/2 at hj
  apply sub_eq_zero.mp
  apply (cos_eq_one_iff_of_lt_of_lt (x := p t 0-q 0) (by linarith) (by linarith)).mp
  linarith only [hl,cos_le_one (p t 0-q 0)]

end
end Tidal.Still
