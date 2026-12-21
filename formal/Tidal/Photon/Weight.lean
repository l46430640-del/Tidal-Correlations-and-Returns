import Tidal.Photon.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

/-- Attach the square of the rest mass to the lapse term only. -/
def weight (a : ℝ) (d : Background) : Background :=
  fun i => if i = 0 then a^2 * d i else d i

theorem continuous_weight : Continuous (fun p : ℝ × Background => weight p.1 p.2) := by
  apply continuous_pi
  intro i; unfold weight; split <;> fun_prop

theorem weighted_last (a : ℝ) (g : FinalGauge o c) (l : ℝ) :
    weight a (last g l) = last g l := by
  ext i
  by_cases e : i = 0
  · subst i; simp [last,weight]
  exact if_neg e

def rescale (a : ℝ) (w : Point) : Point := (weight a w.1,scale a w.2)

section
variable (a : ℝ) (v : Point)

theorem momentum (a : ℝ) (v : Point) : Optical.transverse (rescale a v) = a * Optical.transverse v := by
  change a * v.2.1.2 1 - connection v * (a * v.2.1.1 0) - v.1 8 * (a * v.2.1.1 1) = _
  unfold Optical.transverse
  ring

theorem offset : Optical.residual (rescale a v) = a * Optical.residual v := by
  change a * v.2.1.1 1 - twist v * (a * v.2.1.1 0) = _
  unfold Optical.residual
  ring

theorem quadratic : square (rescale a v) = a^2 * square v := by
  rw [square,momentum,offset]
  change _ + v.1 5 * (a^2 * v.1 0 * height v + (a * v.2.1.1 0 * height v)^2 +
    (a * Optical.residual v)^2) = _
  unfold square
  ring

theorem force_scale : Optical.impulse (rescale a v) = a^2 * Optical.impulse v := by
  rw [Optical.impulse,momentum,offset]
  change -(v.1 5*((a^2*v.1 0/2+(a*v.2.1.1 0)^2*height v)*v.1 2*sin (v.2.1.2 0)
    -a*Optical.residual v*(a*v.2.1.1 0)*v.1 3*sin (v.2.1.2 0))) -
    a*v.2.1.1 0*v.1 7*sin (v.2.1.2 0)*(a*Optical.transverse v) = _
  unfold Optical.impulse
  ring

theorem horizontal : Optical.first (rescale a v) = a * Optical.first v ∧ Optical.second (rescale a v) = a * Optical.second v := by
  constructor
  · rw [Optical.first,momentum,offset]
    change v.1 5*(a*v.2.1.1 0*height v^2-twist v*(a*Optical.residual v))-connection v*(a*Optical.transverse v) = _
    unfold Optical.first
    ring
  rw [Optical.second,momentum,offset]
  change v.1 5*(a*Optical.residual v)-v.1 8*(a*Optical.transverse v) = _
  unfold Optical.second
  ring

theorem covariant : numerator (rescale a v) = a • dilation a (numerator v) := by
  change numerator _ = a • scale a _
  rw [numerator,momentum,force_scale,(horizontal a v).1,(horizontal a v).2]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [numerator,scale]
  all_goals ext i; fin_cases i <;> simp [numerator,scale,sq,mul_assoc]

end

theorem vector_scale (ha : 0 < a) (v : Point) :
    field (rescale a v) = dilation a (field v) := by
  rw [field,covariant,quadratic,sqrt_mul (sq_nonneg _),sqrt_sq ha.le,
    smul_smul,field,map_smul]
  change (v.1 9 / (a * _) * a) • _ = _
  rw [mul_comm a,← div_div,div_mul_cancel₀ _ ha.ne']

end
end Tidal.Photon
