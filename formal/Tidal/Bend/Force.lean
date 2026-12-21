import Tidal.Bend.Ratio

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

theorem product {x y p q : ℝ} (hq : |q| ≤ C) :
    |sin x*p - sin y*q| ≤ |p-q| + C*|x-y| := by
  rw [show sin x*p - sin y*q = sin x*(p-q) + q*(sin x-sin y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
    (mul_le_mul hq (abs_sin_sub_sin_le _ _) (abs_nonneg _) ((abs_nonneg _).trans hq))

theorem force_difference (ht : o.a ≤ t) (hz : z ∈ alive a) (hw : w ∈ alive a)
    (he : w.1.1 = z.1.1) (hc : Controlled g a t C z) (hd : Controlled g a t C w) :
    |force g a t z-force g a t w| ≤
      o.R t*(2*C*band g t*(variation o c a t z w+|z.1.2 0-w.1.2 0|)) := by
  rw [force,force,← mul_sub,abs_mul,abs_of_pos (o.rpos ht)]
  apply mul_le_mul_of_nonneg_left _ (o.rpos ht).le
  apply (product (slope_le ht hw hd)).trans
  rw [mul_add]
  exact add_le_add (slope_ratio ht hz hw he hc hd) le_rfl

end
end Tidal.Bend
