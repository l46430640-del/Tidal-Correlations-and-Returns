import Tidal.Uniqueness.Damped

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mild
noncomputable section
open scoped NNReal

open Real Turn
open scoped Classical
variable {o : Orbit} {t u ε x κ : ℝ}

open Particle Particle.Sky Liouville Uniqueness
variable {a : Mark} {p r : ℝ → Plane} {q : Plane} {C : ℝ}

/-- The factor R/H absorbs the possible growth of the momentum scale. -/
theorem dissipation (ht : o.a ≤ t) :
    -o.n t + o.j t^2/(2*o.h t) + growth o t ≤ -o.h t/4 := by
  have hh := o.hpos ht
  have hu : o.p t*tanh (o.s t) ≤ |o.p t| := (le_abs_self (o.p t*tanh (o.s t))).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_tanh _).le)
  have he := o.e_lt ht
  unfold Orbit.e at he
  unfold growth
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_right hu hh.le,
    sq_nonneg (2*|o.p t|-o.h t),sq_abs (o.p t),sq_nonneg (o.h t)]

def barrier (o : Orbit) (t : ℝ) := 4*(o.R t/o.h t)*scale o t

theorem decreases (ht : o.a ≤ t) :
    ∃ v, HasDerivAt (barrier o) v t ∧ v ≤ -o.R t * scale o t := by
  have hh := o.hpos ht
  have hr := o.rpos ht
  have ha := scale_pos ht
  refine ⟨_,((((o.flow t ht).hR.div (o.dh ht) hh.ne').const_mul 4).mul (dscale ht)),?_⟩
  have he := mul_le_mul_of_nonneg_right (dissipation ht)
    (show 0 ≤ 4*o.R t/o.h t*scale o t by positivity)
  simp only [Pi.div_apply]
  field_simp at he ⊢
  linarith only [he]

end
end Tidal.Mild
