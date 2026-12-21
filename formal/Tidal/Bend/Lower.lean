import Tidal.Bend.Charge

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

theorem memory (g : FinalGauge o c) (t : ℝ) (z : Space) :
    kinetic o c t z - 2*o.n t*(z.1.1 1 - Scattering.offset o c*z.1.1 0) +
      z.1.1 0*g.memory t (z.1.2 0) = mechanical g z := by
  change z.1.2 1 - A₁ o c t (z.1.2 0)*z.1.1 0 - A₂ o t*z.1.1 1 - _ + _ = _
  unfold A₂ FinalGauge.memory mechanical
  ring


theorem residual_lower (ht : o.a ≤ t) (hz : z ∈ alive a)
    (he : d*o.h t ≤ |z.1.1 1-shear o c t (z.1.2 0)*z.1.1 0|) :
    d*(√(o.φ t)*o.h t) ≤ frequency o c a t z := by
  have hv : |√(o.φ t)*Optical.residual (point o c t z)| ≤ frequency o c a t z :=
    (component (wave o c t z) 2).trans (wave_le ht c hz)
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hv
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans hv

theorem charge_lower (g : FinalGauge o c) (ht : o.a ≤ t) (hz : z ∈ alive a)
    (hm : d*mean g t ≤ |2*o.n t*(z.1.1 1-Scattering.offset o c*z.1.1 0)-
      z.1.1 0*g.memory t (z.1.2 0)|)
    (he : |mechanical g z| ≤ d/2*mean g t) :
    d/2*mean g t ≤ frequency o c a t z := by
  have hi := abs_sub (kinetic o c t z) (mechanical g z)
  have hh : kinetic o c t z-mechanical g z =
      2*o.n t*(z.1.1 1-Scattering.offset o c*z.1.1 0)-z.1.1 0*g.memory t (z.1.2 0) := by
    linarith only [memory g t z]
  rw [hh] at hi
  linarith only [hi,hm,he,kinetic_le ht c hz]

theorem envelope_lower (g : FinalGauge o c) (ht : o.a ≤ t) (hd : 0 < d)
    (hr : d*(√(o.φ t)*o.h t) ≤ frequency o c a t z)
    (hm : d/2*mean g t ≤ frequency o c a t z) :
    band g t ≤ (3/d)*frequency o c a t z := by
  have he : √(o.φ t*o.e t) ≤ √(o.φ t)*o.h t := by
    rw [sqrt_mul (o.φpos ht).le]
    exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨(o.hpos ht).le,(o.e_lt ht).le⟩)
      (sqrt_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,band]
  linarith only [hr,hm,mul_le_mul_of_nonneg_left he hd.le]

end
end Tidal.Bend
