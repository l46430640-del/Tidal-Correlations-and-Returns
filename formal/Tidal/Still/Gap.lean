import Tidal.Still.Pair
import Tidal.Still.Difference
import Tidal.Still.Monotone

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
variable {C : ℝ}

def distance (o : Orbit) (p r : ℝ → Plane) (t : ℝ) :=
  (p t 0-r t 0)^2+(vertical o p t-vertical o r t)^2

theorem distance_bound (hp : Flight o a p) (hr : Flight o a r)
    (hp' : Tendsto p atTop (𝓝 q)) (hr' : Tendsto r atTop (𝓝 q))
    (hm : a.m = 0) (hk : a.k = 0) (hz : q 1 = 0) :
    ∀ᶠ t in atTop, 0 ≤ distance o p r t ∧ distance o p r t ≤ 262208*width o t^2 := by
  filter_upwards [late o,eventually_ge_atTop (0:ℝ)] with t hl ht
  have hw : |p t 0-r t 0| ≤ 512*width o t := by
    linarith only [angle hp hm hk hp' hz ht hl,angle hr hm hk hr' hz ht hl,
      abs_sub_le (p t 0) (q 0) (r t 0),abs_sub_comm (q 0) (r t 0)]
  have hy : |vertical o p t-vertical o r t| ≤ 8*width o t := by
    linarith only [abs_sub (vertical o p t) (vertical o r t),rest hp hm hk hp' hz ht,
      rest hr hm hk hr' hz ht,wide (hp.zero.le.trans ht)]
  unfold distance
  refine ⟨by positivity,?_⟩
  linarith only [sq_le_sq.mpr (hw.trans (le_abs_self _)),sq_le_sq.mpr (hy.trans (le_abs_self _))]

theorem distance_deriv (hp : Flight o a p) (hr : Flight o a r)
    (hm : a.m = 0) (hk : a.k = 0) (ht : 0 ≤ t) (hl : width o t ≤ 1)
    (hv : |vertical o r t| ≤ 4*(o.R t/o.h t)) (hC : 0 < C)
    (hh : 1 ≤ C*red (o.s t) (p t 0) (vertical o p t))
    (hi : 1 ≤ C*red (o.s t) (r t 0) (vertical o r t)) :
    ∃ v, HasDerivAt (distance o p r) v t ∧
      -(gain o t+multiplier C*cost o t)*distance o p r t ≤ v := by
  have hx := hp.zero.le.trans ht
  have hp' := Uniqueness.flow hp hm hk ht
  have hr' := Uniqueness.flow hr hm hk ht
  refine ⟨_,((hp'.1.sub hr'.1).pow 2).add ((hp'.2.2.sub hr'.2.2).pow 2),?_⟩
  have he := compare hx hl hC (difference_x hC hh hi hx hl hv)
    (push_change _ _ _ _ _ hC hh)
  simp only [distance,Pi.sub_apply]
  linarith only [he]

end
end Tidal.Still
