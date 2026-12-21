import Tidal.Scattering.Impulse
import Tidal.Uniqueness.Reach

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Scattering
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {t c l s K U : ℝ}
/-- The mean connection after removal of the leading impulse.
The angular average can be read off at the current time. -/
def impulseMean (o : Orbit) (t : ℝ) := 4*o.n t^2+o.φ t

theorem mean_bounds (ht : o.a ≤ t) :
    4*o.n t^2 ≤ impulseMean o t ∧ impulseMean o t ≤ 4*o.n t*o.h t := by
  refine ⟨le_add_of_nonneg_right (o.φpos ht).le,?_⟩
  have he := o.constraint ht
  unfold Orbit.e at he
  unfold impulseMean
  linarith only [he,sq_nonneg (o.p t),sq_nonneg (o.j t)]

theorem mean_pos (ht : o.a ≤ t) : 0 < impulseMean o t :=
  (mul_pos (by norm_num : (0:ℝ)<4) (sq_pos_of_pos (o.npos ht))).trans_le (mean_bounds ht).1

theorem dmean (ht : o.a ≤ t) :
    HasDerivAt (impulseMean o) (-(2*o.h t*o.φ t)) t := by
  have hf := o.flow t ht
  refine ((((hf.hn.pow 2).const_mul 4).add hf.hφ)).congr_deriv ?_
  simp only [Orbit.h]
  ring

theorem mean_zero (o : Orbit) : Tendsto (impulseMean o) atTop (𝓝 0) := by
  have he := (o.h_zero.pow 2).const_mul 4
  norm_num at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact (eventually_ge_atTop o.a).mono fun _ ht => (mean_pos ht).le
  filter_upwards [eventually_ge_atTop o.a] with t ht
  linarith only [(mean_bounds ht).2,mul_le_mul_of_nonneg_right (o.n_lt ht).le (o.hpos ht).le]

end
end Tidal.Scattering
