import Tidal.Bend.Harmonic
import Tidal.Bend.Gradient

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

theorem mass_le (g : FinalGauge o c) (ht : o.a ≤ t) (hr : o.R t ≤ o.h t)
    (hd : 0 < d) (he : d*(√(o.φ t)*o.h t) ≤ frequency o c a t z) :
    2*|massWave o a t| ≤ a^2/d * band g t * frequency o c a t z := by
  have hf := o.φpos ht
  have hb : √(o.φ t)*|o.j t| ≤ band g t := by
    have hj : |o.j t| ≤ √(o.e t) := by
      apply le_sqrt_of_sq_le
      rw [sq_abs,Orbit.e]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [band,sqrt_mul hf.le]
    exact (mul_le_mul_of_nonneg_left hj (sqrt_nonneg _)).trans (le_add_of_nonneg_left
      (Memory.positive g ht).le)
  have hc : d*(√(o.φ t)*o.R t) ≤ frequency o c a t z :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (sqrt_nonneg _)) hd.le).trans he
  have hp := mul_le_mul hb hc (mul_nonneg hd.le (mul_nonneg (sqrt_nonneg _) (o.rpos ht).le))
    (Memory.pos g ht).le
  have hq : √(o.φ t)*|o.j t| *(d*(√(o.φ t)*o.R t)) =
      d*o.R t*o.φ t*|o.j t| := by
    linear_combination d*o.R t*|o.j t| *sq_sqrt hf.le
  rw [hq] at hp
  unfold massWave
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (o.rpos ht).le) hf.le),
    div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg a)]

end
end Tidal.Bend
