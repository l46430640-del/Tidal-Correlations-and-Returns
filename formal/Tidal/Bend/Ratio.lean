import Tidal.Bend.Variation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

theorem ratio {r s p q : ℝ} (hr : 0 < r) (hs : 0 < s) (hq : |q/s| ≤ C) :
    |p/r-q/s| ≤ (|p-q| + C*|r-s|)/r := by
  rw [le_div_iff₀ hr,← abs_of_pos hr,← abs_mul,abs_of_pos hr]
  have he : (p/r-q/s)*r = (p-q)-q/s*(r-s) := by field_simp; ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hq (abs_nonneg _))

def variation (o : Orbit) (c a t : ℝ) (z w : Space) :=
  (‖wave o c t z-wave o c t w‖ +
    |frequency o c a t z-frequency o c a t w|) / frequency o c a t z

theorem angular_difference (ht : o.a ≤ t) (hz : z ∈ alive a) (hw : w ∈ alive a) (c : ℝ) :
    |angular o c a t z-angular o c a t w| ≤ o.R t * variation o c a t z w := by
  have hr := frequency_pos ht c hz
  have hs := frequency_pos ht c hw
  rw [angular,angular,← mul_sub,abs_mul,abs_of_pos (o.rpos ht)]
  apply mul_le_mul_of_nonneg_left _ (o.rpos ht).le
  have hh : |kinetic o c t w / frequency o c a t w| ≤ 1 := by
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,one_mul]; exact kinetic_le ht c hw
  apply (ratio hr hs hh).trans
  rw [one_mul]
  exact div_le_div_of_nonneg_right (add_le_add (component (wave o c t z-wave o c t w) 0) le_rfl)
    hr.le

theorem slope_ratio (ht : o.a ≤ t) (hz : z ∈ alive a) (hw : w ∈ alive a)
    (he : w.1.1 = z.1.1) (hc : Controlled g a t C z) (hd : Controlled g a t C w) :
    |slope g a t z/frequency o c a t z-slope g a t w/frequency o c a t w| ≤
      2*C*band g t*variation o c a t z w := by
  have hr := frequency_pos ht c hz
  apply (ratio hr (frequency_pos ht c hw) (slope_le ht hw hd)).trans
  rw [variation,← mul_div_assoc,mul_add]
  apply div_le_div_of_nonneg_right _ hr.le
  apply add_le_add _ le_rfl
  apply (slope_difference g a t he).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [hc.harmonic,norm_nonneg (coefficient g t (z.1.1 0))]

end
end Tidal.Bend
