import Tidal.Mild.Quiet
import Tidal.Scattering.Memory

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Memory
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Optical
open scoped Classical
variable {o : Orbit} {t c l s K U : ℝ} {g : FinalGauge o c}

/-- The angular mean of the remaining connection after removing its
leading twist. Its derivative has a sign even when the wave oscillates. -/
def mean (g : FinalGauge o c) (t : ℝ) := g.memory t (π/2)

theorem value (g : FinalGauge o c) (ht : o.a ≤ t) :
    mean g t = 4*o.n t^2+o.φ t := g.mean_identity ht

theorem bounds (g : FinalGauge o c) (ht : o.a ≤ t) :
    4*o.n t^2 ≤ mean g t ∧ mean g t ≤ 4*o.n t*o.h t := by
  rw [mean,g.mean_identity ht]
  exact mean_bounds ht

theorem positive (g : FinalGauge o c) (ht : o.a ≤ t) : 0 < mean g t := by
  rw [value g ht]
  exact mean_pos ht

theorem derivative (g : FinalGauge o c) (ht : o.a ≤ t) :
    HasDerivAt (mean g) (-(2*o.h t*o.φ t)) t := by
  have hd := g.dmemory ht (π/2)
  rw [cos_pi_div_two,mul_zero,sub_zero,neg_mul] at hd
  exact hd

theorem harmonic (g : FinalGauge o c) (ht : o.a ≤ t) :
    |waveA o t-g.wave| ≤ mean g t/2 := by
  rw [mean,g.mean_identity ht]
  exact g.wave_bound ht

theorem compare (g : FinalGauge o c) (ht : o.a ≤ t) (x : ℝ) :
    mean g t/2 ≤ g.memory t x ∧ g.memory t x ≤ 3/2*mean g t := by
  rw [mean,g.mean_identity ht]
  exact g.relative ht x

end
end Tidal.Memory
