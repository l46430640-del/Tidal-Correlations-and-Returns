import Tidal.Guard.Beam

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical
open Tidal.Precision

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data

variable {M U : Mat} {v : Velocity}

theorem Moments.scale (h : Moments M) (c : ℂ) : Moments (c • M) := by
  rw [Moments,Balanced,smul_pow,power_smul,invariant_smul,norm_mul,norm_pow,power_smul,
    cubic,smul_pow,Matrix.trace_smul,smul_eq_mul,norm_mul,norm_pow]
  unfold Moments Balanced cubic at h
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.1 (show 0 ≤ ‖c‖^8 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h.2 (show 0 ≤ ‖c‖^12 by positivity)]

theorem Moments.triad (h : Moments M) (hu : Gauge.Rotation U) (e : Axis → Boost.Four) :
    Moments (reframe e U M) := by
  simpa only [Moments,Balanced,reframe,Precision.invariant,cubic,← map_pow,Gauge.unmapped,
    Gauge.rotate hu.ortho,Gauge.power_eq hu,Gauge.trace,Gauge.norm,
    Matrix.trace_mul_cycle,hu.ortho,one_mul] using h

theorem transfer_beam (hv : v.unit)
    (h : power (attenuate v (M^2)) * ‖invariant M‖^2 <
      4 * power (attenuate v M) * ‖cubic M‖^2 ∧
      power (attenuate v (M^2))^3 < 2 * power (attenuate v M)^3 * ‖cubic M‖^2) : Moments (turn v M) := by
  have hn : 0 < ‖((Optics.amp v^2:ℝ):ℂ)‖^2 := by
    have hp : 0 < Optics.amp v := div_pos one_pos hv.1
    rw [Complex.norm_real,Real.norm_eq_abs]
    positivity
  simp only [Moments,Balanced,Precision.invariant,cubic,turn,Gauge.rotate (Boost.orthogonal hv),
    Matrix.trace_mul_cycle,Boost.orthogonal hv,one_mul]
  simp only [attenuate,power_smul,turn,Precision.invariant,cubic] at h
  constructor
  · apply le_of_mul_le_mul_left _ hn
    linarith only [h.1]
  apply le_of_mul_le_mul_left _ (pow_pos hn 3)
  linarith only [h.2]

end
end Tidal.Guard
