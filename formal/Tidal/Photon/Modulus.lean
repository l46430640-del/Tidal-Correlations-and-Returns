import Tidal.Photon.Bounds

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {s : ℝ}

theorem longitudinal (h₀ : o.a = 0) (hs : 0 ≤ s) (ht : 0 ≤ t) (g : FinalGauge o c)
    (a : ℝ) (z : Space) :
    |(scale |a| (Optical.phase o c z s)).1.2 1 - (scale |a| (Optical.phase o c z t)).1.2 1| ≤
      swing g a (|a| * z.1.1 0) * |horizon o s-horizon o t| := by
  let v := fun r => scale |a| (Optical.phase o c z r)
  let d := |a| * z.1.1 0 * g.wave
  have he : (v s).1.2 1 - (v t).1.2 1 = mechanical g (v s) - mechanical g (v t) +
      d*(cos (angle o c z.1 s)-cos (angle o c z.1 t)) := by
    change _ = (v s).1.2 1 - (g.dc+g.wave*cos (angle o c z.1 s))*(|a| * z.1.1 0) -
      2*o.n o.a*(|a| * z.1.1 1) - ((v t).1.2 1 - (g.dc+g.wave*cos (angle o c z.1 t))*
      (|a| * z.1.1 0) - 2*o.n o.a*(|a| * z.1.1 1)) + _
    unfold d
    ring
  rw [swing,add_mul,he]
  apply (abs_add_le _ _).trans
  refine add_le_add (change_bound h₀ hs ht g a z) ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_cos_sub_cos_le _ _).trans (axial h₀ hs ht c z))
    (abs_nonneg _)

def pace (g : FinalGauge o c) (a m : ℝ) :=
  max (max 1 (swing g a m)) (max (firstBound o c) (secondBound o))

theorem pace_continuous (g : FinalGauge o c) :
    Continuous (fun z : ℝ × Space => pace g z.1 (z.2.1.1 0)) := by
  unfold pace swing recoil
  fun_prop

theorem pace_pos (g : FinalGauge o c) (a m : ℝ) : 0 < pace g a m :=
  one_pos.trans_le ((le_max_left ..).trans (le_max_left ..))

theorem motion_bound (h₀ : o.a = 0) (hs : 0 ≤ s) (ht : 0 ≤ t) (g : FinalGauge o c)
    (a : ℝ) (z : Space) :
    dist (scale |a| (Optical.phase o c z s)) (scale |a| (Optical.phase o c z t)) ≤
      pace g a (|a| * z.1.1 0) * |horizon o s-horizon o t| := by
  let m := |a| * z.1.1 0
  let D := |horizon o s-horizon o t|
  have hd : 0 ≤ D := abs_nonneg _
  have hp := (mul_nonneg (pace_pos g a m).le hd)
  rw [Prod.dist_eq,max_le_iff,Prod.dist_eq,max_le_iff]
  refine ⟨⟨by change dist (|a| • z.1.1) (|a| • z.1.1) ≤ _; rwa [dist_self],
    (dist_pi_le_iff hp).mpr ?_⟩,(dist_pi_le_iff hp).mpr ?_⟩
  · intro i; rw [Real.dist_eq]
    fin_cases i
    · exact (axial h₀ hs ht c z).trans (le_mul_of_one_le_left hd
        ((le_max_left ..).trans (le_max_left ..)))
    exact (longitudinal h₀ hs ht g a z).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..)) hd)
  have hv := (flies h₀ (marks o c z.1) z.1.2).projects
  intro i; rw [Real.dist_eq]
  fin_cases i
  · change |z.2 0 + X _ _ _ _ _ - (z.2 0 + X _ _ _ _ _)| ≤ _
    rw [add_sub_add_left_eq_sub]
    exact (oscillation h₀ hs ht (K := firstBound o c) (f := X o c (marks o c z.1) (ray o c z.1))
      (fun u hu => ⟨_,primitive_deriv (fun _ hr => (hv.cyclic hr c).continuousWithinAt) hu,
        (cyclic_le hv hu c).1⟩)).trans (mul_le_mul_of_nonneg_right
          ((le_max_left ..).trans (le_max_right ..)) hd)
  change |z.2 1 + Y _ _ _ _ - (z.2 1 + Y _ _ _ _)| ≤ _
  rw [add_sub_add_left_eq_sub]
  exact (oscillation h₀ hs ht (K := secondBound o) (f := Y o (marks o c z.1) (ray o c z.1))
    (fun u hu => ⟨_,primitive_deriv (fun _ hr => (hv.planar hr).continuousWithinAt) hu,
      (cyclic_le hv hu c).2⟩)).trans (mul_le_mul_of_nonneg_right
        ((le_max_right ..).trans (le_max_right ..)) hd)

end
end Tidal.Photon
