import Tidal.Still.Curve

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Tidal.Frame Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
theorem ratio (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0) (ht : 0 ≤ t) :
    (velocity o a p t).b/(velocity o a p t).G =
      vertical o p t/red (o.s t) (p t 0) (vertical o p t) := by
  have hx := hp.zero.le.trans ht
  have hb := base_pos hx (p t 0)
  change p t 1/base o t (p t 0)/(packet o a p t/base o t (p t 0)) = _
  rw [div_div_div_cancel_right₀ hb.ne',Uniqueness.split hx hm hk,Uniqueness.vertical,div_mul_eq_div_div]

theorem slow (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0)
    (hp' : Tendsto p atTop (𝓝 q)) (hz : q 1 = 0) :
    Tendsto (fun t => (velocity o a p t).b/(velocity o a p t).G) atTop (𝓝 0) := by
  by_cases hq : sin (q 0) = 0
  · apply tendsto_const_nhds.congr'
    filter_upwards [stationary hp hp' hm hk hz hq,eventually_ge_atTop (0:ℝ)] with t hh ht
    rw [ratio hp hm hk ht,Uniqueness.vertical,hh.2,zero_div,zero_div]
  obtain ⟨D,hD,hl⟩ := red_lower hp' hq o
  have hd := (vanishes o).const_mul (4*D)
  rw [mul_zero] at hd
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (.of_forall fun _ => dist_nonneg)
  filter_upwards [hl,eventually_ge_atTop (0:ℝ)] with t hh ht
  rw [Real.dist_eq,sub_zero,ratio hp hm hk ht]
  apply (red_factor hh _).trans
  linarith only [mul_le_mul_of_nonneg_left (rest hp hm hk hp' hz ht) hD.le,
    mul_le_mul_of_nonneg_left (wide (hp.zero.le.trans ht)) hD.le]

end
end Tidal.Still
