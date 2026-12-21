import Tidal.Mild.Speed
import Tidal.Return.Amplitude

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}

/-- Reciprocal amplitude. The radial wave number is absorbed in R. -/
def width (o : Orbit) (t : ℝ) := o.R t / √(o.e t)
def gain (o : Orbit) (t : ℝ) := o.n t*o.p t^2/o.e t

theorem active (ht : o.a ≤ t) : 0 < o.e t :=
  (div_pos_iff_of_pos_right (sq_pos_of_pos (o.rpos ht))).mp (o.amp_pos ht)

theorem positive (ht : o.a ≤ t) : 0 < width o t :=
  div_pos (o.rpos ht) (sqrt_pos.mpr (active ht))

theorem narrow (ht : o.a ≤ t) :
    width o t = (√(o.amp t))⁻¹ := by
  rw [Orbit.amp,sqrt_div (active ht).le,sqrt_sq (o.rpos ht).le,inv_div,width]

theorem vanishes (o : Orbit) : Tendsto (width o) atTop (𝓝 0) := by
  apply (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp o.amplitude)).congr'
  filter_upwards [eventually_ge_atTop o.a] with t ht using (narrow ht).symm

theorem wide (ht : o.a ≤ t) : o.R t/o.h t ≤ width o t :=
  div_le_div_of_nonneg_left (o.rpos ht).le (sqrt_pos.mpr (active ht))
    (sqrt_le_iff.mpr ⟨(o.hpos ht).le,(o.e_lt ht).le⟩)

theorem dw (ht : o.a ≤ t) :
    HasDerivAt (width o) (-gain o t*width o t) t := by
  have he := active ht
  have hs := sqrt_pos.mpr he
  refine ((o.flow _ ht).hR.div ((o.de ht).sqrt he.ne') hs.ne').congr_deriv ?_
  unfold width gain
  field_simp
  rw [sq_sqrt he.le,Orbit.e]
  ring

theorem cost_aux (ht : o.a ≤ t) : o.p t^2 ≤ 4*gain o t*o.h t := by
  have he := active ht
  have hn := o.npos ht
  unfold gain
  field_simp
  have hl : o.e t ≤ 4*o.n t*o.h t := by
    linarith only [o.constraint ht,o.φpos ht,sq_nonneg (o.n t)]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (o.p t))]

end
end Tidal.Still
