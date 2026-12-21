import Tidal.Bend.Lower
import Tidal.Bend.Mass
import Tidal.Bend.Motion

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

structure Controlled (g : FinalGauge o c) (a t C : ℝ) (z : Space) : Prop where
  harmonic : ‖coefficient g t (z.1.1 0)‖ ≤ C*band g t
  mass : 2*|massWave o a t| ≤ C*band g t*frequency o c a t z

theorem control (g : FinalGauge o c) (ht : o.a ≤ t) (hr : o.R t ≤ o.h t)
    (hz : z ∈ alive a) (hd : 0 < d) (he : d*(√(o.φ t)*o.h t) ≤ frequency o c a t z) :
    Controlled g a t (|z.1.1 0| + a^2/d) z := by
  have hp := (Memory.pos g ht).le
  constructor
  · exact (harmonic_bound g ht _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hd.le)) hp)
  exact (mass_le g ht hr hd he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hp)
    (frequency_pos ht c hz).le)

theorem slope_le (ht : o.a ≤ t) (hz : z ∈ alive a) (hc : Controlled g a t C z) :
    |slope g a t z / frequency o c a t z| ≤ 2*C*band g t := by
  have hp := frequency_pos ht c hz
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,slope]
  apply (abs_sub _ _).trans
  have hw := abs_real_inner_le_norm (coefficient g t (z.1.1 0)) (wave o c t z)
  have hh := hw.trans (mul_le_mul hc.harmonic (wave_le ht c hz) (norm_nonneg _)
    ((norm_nonneg _).trans hc.harmonic))
  linarith only [hh,hc.mass,abs_nonneg (massWave o a t)]

theorem force_le (ht : o.a ≤ t) (hz : z ∈ alive a) (hc : Controlled g a t C z) :
    |force g a t z| ≤ 2*C*(o.R t*band g t) := by
  rw [force,abs_mul,abs_of_pos (o.rpos ht),abs_mul]
  have hu := (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one (z.1.2 0))).trans
    (slope_le ht hz hc)
  linarith only [mul_le_mul_of_nonneg_left hu (o.rpos ht).le]

end
end Tidal.Bend
