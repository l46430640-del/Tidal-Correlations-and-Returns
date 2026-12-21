import Tidal.Still.Gap
import Tidal.Still.Stationary

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
theorem same (hp : Flight o a p) (hr : Flight o a r)
    (he : ∃ᶠ t in atTop, p t 0-r t 0 = 0 ∧ p t 1-r t 1 = 0) : p 0 = r 0 := by
  obtain ⟨t,⟨h0,h1⟩,ht⟩ := (he.and_eventually (eventually_ge_atTop 0)).exists
  have hh : p t = r t := by
    ext i
    fin_cases i
    · exact sub_eq_zero.mp h0
    exact sub_eq_zero.mp h1
  apply sheet_inj a (State.chart o 0) ht
  exact (hp.eq ht).symm.trans (hh.trans (hr.eq ht))

theorem interior (hp : Flight o a p) (hr : Flight o a r)
    (hp' : Tendsto p atTop (𝓝 q)) (hr' : Tendsto r atTop (𝓝 q))
    (hm : a.m = 0) (hk : a.k = 0) (hz : q 1 = 0) (hq : sin (q 0) ≠ 0) :
    p 0 = r 0 := by
  obtain ⟨A,hA,hl⟩ := red_lower hp' hq o
  obtain ⟨B,hB,hu⟩ := red_lower hr' hq o
  have he : ∀ᶠ t in atTop, distance o p r t ≤ 0 := by
    apply rigid (K := multiplier (A+B)) (by unfold multiplier;positivity)
      (distance_bound hp hr hp' hr' hm hk hz)
    filter_upwards [hl,hu,late o,eventually_ge_atTop (0:ℝ)] with t hh hi ht' ht
    refine distance_deriv hp hr hm hk ht ht' (rest hr hm hk hr' hz ht) (add_pos hA hB)
      (hh.trans ?_) (hi.trans ?_)
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (red_pos ..).le
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (red_pos ..).le
  apply same hp hr
  apply Eventually.frequently
  filter_upwards [he,eventually_ge_atTop o.a] with t ht ht'
  unfold distance at ht
  have h1 : p t 0-r t 0 = 0 := by nlinarith
  have h2 : vertical o p t-vertical o r t = 0 := by nlinarith
  exact ⟨h1,sub_eq_zero.mpr ((div_left_inj' (scale_pos ht').ne').mp (sub_eq_zero.mp h2))⟩

theorem unique (hp : Flight o a p) (hr : Flight o a r)
    (hp' : Tendsto p atTop (𝓝 q)) (hr' : Tendsto r atTop (𝓝 q))
    (hm : a.m = 0) (hk : a.k = 0) (hz : q 1 = 0) : p 0 = r 0 := by
  by_cases hq : sin (q 0) = 0
  · apply same hp hr
    apply Eventually.frequently
    filter_upwards [stationary hp hp' hm hk hz hq,
      stationary hr hr' hm hk hz hq] with t hl hu
    simp only [hl.1,hl.2,hu.1,hu.2,sub_self,and_self]
  exact interior hp hr hp' hr' hm hk hz hq

/-- Uniqueness at rest is independent of transverse light travel. -/
theorem pinned (hp : Flight o a p) (hp' : Tendsto p atTop (𝓝 q))
    (hm : a.m = 0) (hk : a.k = 0) (hz : q 1 = 0) (hq : sin (q 0) = 0) (ht : 0 ≤ t) :
    p t = q := by
  have hr : Flight o a (fun _ => q) := by
    refine ⟨hp.zero,fun u _ => ?_⟩
    have he : (back o u).drive a q = 0 := by
      ext i
      fin_cases i <;> simp [Sky.drive,Sky.force,Sky.slope,Sky.L,hm,hk,hz,hq]
    rw [he]
    exact hasDerivAt_const u q
  rw [hp.eq ht,unique hp hr hp' tendsto_const_nhds hm hk hz]
  exact (hr.eq ht).symm

end
end Tidal.Still
