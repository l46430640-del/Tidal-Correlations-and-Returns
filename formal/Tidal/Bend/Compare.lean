import Tidal.Bend.Force

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

variable {U : ℝ}

theorem variation_le (ht : o.a ≤ t) (hz : z ∈ alive a) (hw : w ∈ alive a)
    (he : w.1.1 = z.1.1) (hc : Controlled g a t C z)
    (hb : band g t ≤ b * frequency o c a t z)
    (hx : |z.1.2 0-w.1.2 0| ≤ U) (hy : |mechanical g z-mechanical g w| ≤ mean g t*U) :
    variation o c a t z w ≤ (2+3*C)*b*U := by
  have hu := (abs_nonneg _).trans hx
  have hC := (norm_nonneg _).trans hc.harmonic
  have hi := (Bend.change g t he).trans (add_le_add
    (hy.trans (mul_le_mul_of_nonneg_right (mean_le g t) hu))
    (mul_le_mul hx hc.harmonic (norm_nonneg _) hu))
  have hj := (frequency_difference ht hz hw hc).trans (add_le_add hi
    (mul_le_mul_of_nonneg_left hx hC))
  have hp := nonneg_of_mul_nonneg_left hC (Memory.pos g ht)
  rw [variation,div_le_iff₀ (frequency_pos ht c hz)]
  linarith only [hi,hj,mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (2+3*C)*U by positivity)]

def major (C b : ℝ) := ((2+3*C)*b+1)*(1+2*C)

theorem compare (ht : o.a ≤ t) (hz : z ∈ alive a) (hw : w ∈ alive a)
    (he : w.1.1 = z.1.1) (hc : Controlled g a t C z) (hd : Controlled g a t C w)
    (hb : band g t ≤ b * frequency o c a t z)
    (hx : |z.1.2 0-w.1.2 0| ≤ U) (hy : |mechanical g z-mechanical g w| ≤ mean g t*U) :
    |angular o c a t z-angular o c a t w| ≤ major C b * U * o.R t ∧
    |force g a t z-force g a t w| ≤ major C b * U * (o.R t*band g t) := by
  have hv := variation_le ht hz hw he hc hb hx hy
  have hR := o.rpos ht
  have hB := Memory.pos g ht
  have hu := (abs_nonneg _).trans hx
  have hp := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hc.harmonic) hB
  have hq := nonneg_of_mul_nonneg_left (hB.le.trans hb) (frequency_pos ht c hz)
  have hl : 0 ≤ (2+3*C)*b + 1 := by positivity
  constructor
  · apply (angular_difference ht hz hw c).trans
    rw [mul_comm _ (o.R t)]
    apply mul_le_mul_of_nonneg_left _ hR.le
    exact hv.trans (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right one_pos.le)
      (le_mul_of_one_le_right hl (by linarith only [hp]))) hu)
  apply (force_difference ht hz hw he hc hd).trans
  have hh : 2*C*((2+3*C)*b + 1) ≤ major C b := by unfold major; linarith only [hl]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hv hx)
    (show 0 ≤ o.R t*(2*C*band g t) by positivity),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ U*(o.R t*band g t) by positivity)]

end
end Tidal.Bend
