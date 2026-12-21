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

def slope (g : FinalGauge o c) (a t : ℝ) (z : Space) :=
  ⟪coefficient g t (z.1.1 0),wave o c t z⟫ - massWave o a t

theorem pairing (x y : V) :
    ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,mul_comm]

theorem impulse (g : FinalGauge o c) (ht : o.a ≤ t) (a : ℝ) (z : Space) :
    Optical.impulse (shell o c a t z) + g.wave * sin (z.1.2 0) * kinetic o c t z * z.1.1 0 =
      sin (z.1.2 0) * slope g a t z := by
  let v := point o c t z
  rw [slope,pairing]
  change -(o.φ t*((a^2*o.R t/2+(z.1.1 0)^2*height v)*o.j t*sin (z.1.2 0)
    -Optical.residual v*z.1.1 0*o.p t*sin (z.1.2 0))) -
      z.1.1 0*waveA o t*sin (z.1.2 0)*kinetic o c t z + _ =
    sin (z.1.2 0) * (z.1.1 0*(g.wave-waveA o t)*kinetic o c t z +
      -√(o.φ t)*(z.1.1 0*o.j t)*(√(o.φ t)*(z.1.1 0*height v)) +
      √(o.φ t)*(z.1.1 0*o.p t)*(√(o.φ t)*Optical.residual v) - massWave o a t)
  unfold massWave
  linear_combination (sin (z.1.2 0) * ((z.1.1 0)^2 * o.j t * height v -
    z.1.1 0 * o.p t * Optical.residual v)) * sq_sqrt (o.φpos ht).le


def angular (o : Orbit) (c a t : ℝ) (z : Space) :=
  o.R t * (kinetic o c t z / frequency o c a t z)

def force (g : FinalGauge o c) (a t : ℝ) (z : Space) :=
  o.R t * (sin (z.1.2 0) * (slope g a t z / frequency o c a t z))

theorem field_components (g : FinalGauge o c) (ht : o.a ≤ t) (a : ℝ) (z : Space) :
    let v := o.R t • field (shell o c a t z)
    v.1.2 0 = angular o c a t z ∧
      v.1.2 1 - g.wave * (-sin (z.1.2 0) * v.1.2 0) * z.1.1 0 = force g a t z := by
  let D := frequency o c a t z
  change o.R t * (1 / D * kinetic o c t z) = angular o c a t z ∧
    o.R t * (1 / D * Optical.impulse (shell o c a t z)) -
      g.wave * (-sin (z.1.2 0) * (o.R t * (1 / D * kinetic o c t z))) * z.1.1 0 = _
  unfold D force angular
  constructor
  · ring
  linear_combination (o.R t / frequency o c a t z) * impulse g ht a z

end
end Tidal.Bend
