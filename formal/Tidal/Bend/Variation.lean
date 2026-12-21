import Tidal.Bend.Control

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

/-- Comparing squared energies avoids differentiating the square root
of the mass term at a pole. -/
theorem roots {r s b : ℝ} {v w : V} (hr : 0 < r) (hs : 0 < s)
    (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ s)
    (he : |r^2-s^2-(‖v‖^2-‖w‖^2)| ≤ b*r) :
    |r-s| ≤ ‖v-w‖ + b := by
  have hb := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans he) hr
  have hi : |‖v‖^2-‖w‖^2| ≤ ‖v-w‖ * (r+s) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm]
    exact mul_le_mul (abs_norm_sub_norm_le v w) (add_le_add hv hw)
      (by positivity) (norm_nonneg _)
  have hj := abs_sub (r^2-s^2-(‖v‖^2-‖w‖^2)) (-(‖v‖^2-‖w‖^2))
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg] at hj
  replace hj := hj.trans (add_le_add he hi)
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos hr hs),mul_comm] at hj
  apply le_of_mul_le_mul_right _ (add_pos hr hs)
  linarith only [hj,mul_nonneg hb hs.le]

theorem frequency_difference (ht : o.a ≤ t) (hz : z ∈ alive a) (hw : w ∈ alive a)
    (hc : Controlled g a t C z) :
    |frequency o c a t z-frequency o c a t w| ≤
      ‖wave o c t z-wave o c t w‖ + C*band g t*|z.1.2 0-w.1.2 0| := by
  apply roots (frequency_pos ht c hz) (frequency_pos ht c hw) (wave_le ht c hz) (wave_le ht c hw)
  rw [frequency_sq ht c hz,frequency_sq ht c hw]
  have he : height (point o c t z) - height (point o c t w) =
      o.j t * (cos (w.1.2 0) - cos (z.1.2 0)) := by
    change (back o t).C - o.j t*cos (z.1.2 0) -
      ((back o t).C - o.j t*cos (w.1.2 0)) = _
    ring
  rw [add_sub_add_comm,add_sub_cancel_left,← mul_sub,he,← mul_assoc,
    show a^2*o.R t*o.φ t*o.j t = 2*massWave o a t by unfold massWave; ring,
    abs_mul,abs_mul,abs_of_pos two_pos,abs_sub_comm (cos _)]
  rw [mul_right_comm (C*band _ _)]
  exact mul_le_mul hc.mass (abs_cos_sub_cos_le _ _) (abs_nonneg _)
    ((mul_nonneg two_pos.le (abs_nonneg _)).trans hc.mass)

theorem slope_difference (g : FinalGauge o c) (a t : ℝ) (he : w.1.1 = z.1.1) :
    |slope g a t z-slope g a t w| ≤ ‖coefficient g t (z.1.1 0)‖ *
      ‖wave o c t z-wave o c t w‖ := by
  rw [slope,slope,he,sub_sub_sub_cancel_right,← inner_sub_right]
  exact abs_real_inner_le_norm _ _

end
end Tidal.Bend
