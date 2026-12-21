import Tidal.Memory.Mean

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Memory
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Optical
open scoped Classical
variable {o : Orbit} {t c l s K U : ℝ} {g : FinalGauge o c}

def band (g : FinalGauge o c) (t : ℝ) := mean g t + √(o.φ t*o.e t)

theorem mean_le (g : FinalGauge o c) (t : ℝ) : mean g t ≤ band g t :=
  le_add_of_nonneg_right (sqrt_nonneg _)

theorem pos (g : FinalGauge o c) (ht : o.a ≤ t) : 0 < band g t :=
  (positive g ht).trans_le (mean_le g t)

/-- The geometric mean controls the oscillatory part even on short
intervals where it is much larger than the remaining connection. -/
theorem mixed (ht : o.a ≤ t) {u : ℝ} (hu : 0 < u) :
    √(o.φ t*o.e t) ≤ o.n t*u + o.h t*o.φ t/u := by
  have hn := o.npos ht
  have hh := o.hpos ht
  have hf := o.φpos ht
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hl : o.e t ≤ 4*o.n t*o.h t := by
    linarith only [o.constraint ht,hf,sq_nonneg (o.n t)]
  have he : o.n t*u*(o.h t*o.φ t/u) = o.n t*o.h t*o.φ t := by
    field_simp
  linarith only [sq_nonneg (o.n t*u-o.h t*o.φ t/u),he,mul_le_mul_of_nonneg_left hl hf.le]

/-- The same decreasing quantity controls both terms of the force.
No square root of the mean is needed. -/
theorem tail_bounds (h : Travel o l) (g : FinalGauge o c) (ht : 0 ≤ t) :
    o.R t * band g t ≤ 9/8*o.R t*mean g t + (l-horizon o t)*(2*o.h t*o.φ t) := by
  have hu := h.zero.le.trans ht
  have hn := o.npos hu
  have hr := o.rpos hu
  have hv := mul_pos (o.hpos hu) (o.φpos hu)
  have hd : o.R t*(o.h t*o.φ t/(o.n t/2)) ≤ (l-horizon o t)*(2*o.h t*o.φ t) := by
    rw [← mul_div_assoc,div_le_iff₀ (half_pos hn)]
    linarith only [mul_le_mul_of_nonneg_right (area_bound h.zero h.limit ht) hv.le]
  unfold band
  linarith only [hd,mul_le_mul_of_nonneg_left (mixed hu (half_pos hn)) hr.le,
    mul_le_mul_of_nonneg_left (bounds g hu).1 hr.le]

theorem dtail (h : Travel o l) (g : FinalGauge o c) (ht : 0 ≤ t) :
    ∃ v, HasDerivAt (fun u => 9/8*(l-horizon o u)*mean g u) v t ∧
      o.R t * band g t ≤ -v := by
  have hu := h.zero.le.trans ht
  refine ⟨_,(((dhorizon h.zero ht).const_sub l).const_mul (9/8)).mul (derivative g hu),?_⟩
  linarith only [tail_bounds h g ht,mul_pos (h.left ht) (mul_pos (o.hpos hu) (o.φpos hu))]

end
end Tidal.Memory
