import Tidal.Photon.Regular
import Tidal.Comparison.Turn
import Tidal.Memory.Contract

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

def point (o : Orbit) (c t : ℝ) (z : Space) : Point := (sky o c 1 0 t,z)
def kinetic (o : Orbit) (c t : ℝ) (z : Space) := Optical.transverse (point o c t z)

def wave (o : Orbit) (c t : ℝ) (z : Space) : V :=
  !₂[kinetic o c t z,√(o.φ t) * (z.1.1 0 * height (point o c t z)),
    √(o.φ t) * Optical.residual (point o c t z)]

/-- In the final gauge all three components are affine functions of the
mechanical momentum in that gauge and the cosine of the angle. -/
def coefficient (g : FinalGauge o c) (t m : ℝ) : V :=
  !₂[m*(g.wave-waveA o t),-√(o.φ t)*(m*o.j t),√(o.φ t)*(m*o.p t)]


def shell (o : Orbit) (c a t : ℝ) (z : Space) : Point := (sky o c 1 a t,z)
def frequency (o : Orbit) (c a t : ℝ) (z : Space) := √(square (shell o c a t z))
def massWave (o : Orbit) (a t : ℝ) := a^2*o.R t*o.φ t*o.j t/2

theorem frequency_pos (ht : o.a ≤ t) (c : ℝ) (hz : z ∈ alive a) :
    0 < frequency o c a t z := sqrt_pos.mpr (bright ht c 1 hz)

theorem frequency_sq (ht : o.a ≤ t) (c : ℝ) (hz : z ∈ alive a) :
    frequency o c a t z ^ 2 = ‖wave o c t z‖ ^ 2 +
      a^2 * o.R t * o.φ t * height (point o c t z) := by
  have hp : 0 < square (shell o c a t z) := bright ht c 1 hz
  rw [frequency,sq_sqrt hp.le,nsq]
  let v := point o c t z
  change kinetic o c t z ^ 2 + o.φ t * (a^2 * o.R t * height v +
    (z.1.1 0 * height v)^2 + Optical.residual v^2) =
    kinetic o c t z ^ 2 + (√(o.φ t) * (z.1.1 0 * height v)) ^ 2 +
    (√(o.φ t) * Optical.residual v) ^ 2 + _
  rw [mul_pow (√_),mul_pow (√_),sq_sqrt (o.φpos ht).le]
  unfold v
  ring

theorem wave_le (ht : o.a ≤ t) (c : ℝ) (hz : z ∈ alive a) :
    ‖wave o c t z‖ ≤ frequency o c a t z := by
  have hF : 0 < height (point o c t z) := by
    have hh := F_pos (z.1.2 0) (back_good ht)
    rw [Sky.F_eq] at hh
    exact hh
  apply le_of_sq_le_sq _ (frequency_pos ht c hz).le
  rw [frequency_sq ht c hz]
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg _) (o.rpos ht).le) (o.φpos ht).le) hF.le)

theorem component (v : V) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i

theorem kinetic_le (ht : o.a ≤ t) (c : ℝ) (hz : z ∈ alive a) :
    |kinetic o c t z| ≤ frequency o c a t z :=
  (component (wave o c t z) 0).trans (wave_le ht c hz)

end
end Tidal.Bend
