import Tidal.Bend.Direction

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

theorem harmonic_bound (g : FinalGauge o c) (ht : o.a ≤ t) (m : ℝ) :
    ‖coefficient g t m‖ ≤ |m| * band g t := by
  have hm := positive g ht
  have he : 0 ≤ o.e t := by unfold Orbit.e; positivity
  have hp := o.φpos ht
  have hw := pow_le_pow_left₀ (abs_nonneg _) ((harmonic g ht).trans (half_le_self hm.le)) 2
  rw [sq_abs,← neg_sub (g.wave) (waveA o t),neg_sq] at hw
  apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) (pos g ht).le)
  rw [nsq,mul_pow,sq_abs]
  change (m*(g.wave-waveA o t))^2 + (-√(o.φ t)*(m*o.j t))^2 +
    (√(o.φ t)*(m*o.p t))^2 ≤ _
  rw [mul_pow,mul_pow (-√_),mul_pow (√_),neg_sq,sq_sqrt hp.le]
  have hb : mean g t^2 + o.φ t*o.e t ≤ band g t^2 := by
    rw [band,add_sq,sq_sqrt (mul_nonneg hp.le he)]
    linarith only [mul_nonneg hm.le (sqrt_nonneg (o.φ t*o.e t))]
  have hi := mul_le_mul_of_nonneg_left hb (sq_nonneg m)
  unfold Orbit.e at hi
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg m),hi]

def vertical (p : ℝ) : V := !₂[p,0,0]

theorem vertical_norm (p : ℝ) : ‖vertical p‖ = |p| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),nsq]
  simp [vertical]

theorem difference (g : FinalGauge o c) (t : ℝ) (he : w.1.1 = z.1.1) :
    wave o c t z - wave o c t w =
      vertical (mechanical g z - mechanical g w) +
      (cos (z.1.2 0) - cos (w.1.2 0)) • coefficient g t (z.1.1 0) := by
  ext i
  fin_cases i <;>
    simp [wave,vertical,coefficient,kinetic,point,Optical.transverse,connection,Optical.residual,
      height,twist,Photon.sky,Photon.weight,profile,mechanical,FinalGauge.first,he] <;> ring

theorem change (g : FinalGauge o c) (t : ℝ) (he : w.1.1 = z.1.1) :
    ‖wave o c t z - wave o c t w‖ ≤
      |mechanical g z - mechanical g w| + |z.1.2 0-w.1.2 0| * ‖coefficient g t (z.1.1 0)‖ := by
  rw [difference g t he]
  apply (norm_add_le _ _).trans
  rw [vertical_norm,norm_smul,Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (abs_cos_sub_cos_le _ _) (norm_nonneg _))

end
end Tidal.Bend
