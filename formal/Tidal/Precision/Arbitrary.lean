import Tidal.Precision.Uniform

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data

open Axis

def reframe (e : Axis → Boost.Four) (U M : Mat) :=
  (Gauge.parity e).mapMatrix (U*M*Uᵀ)

variable {U : Mat} {e : Axis → Boost.Four} {ε c T : ℝ}

theorem surj (h : Gauge.Rotation U) (N : Mat) : ∃ M, N = reframe e U M := by
  refine ⟨Uᵀ * ((Gauge.parity e).mapMatrix N) * U,?_⟩
  rw [reframe,← mul_assoc,← mul_assoc,mul_eq_one_comm.mp h.ortho,one_mul,mul_assoc,
    mul_eq_one_comm.mp h.ortho,mul_one]
  ext i j
  exact (Gauge.equiv e _).symm

theorem rotated (h : Gauge.Rotation U) (M : Mat) :
    radius (reframe e U M) = radius M ∧
    invariant (reframe e U M) = Gauge.parity e (invariant M) ∧
    special (reframe e U M) = Gauge.parity e (special M) := by
  simp only [reframe,radius,slack,invariant,special,Gauge.unmapped,Gauge.power_eq h,
    ← map_pow,Gauge.trace,Gauge.norm,Gauge.rotate h.ortho,Matrix.trace_mul_cycle,
    h.ortho,one_mul,true_and]
  simp only [map_div₀,map_mul,map_pow,map_ofNat]

theorem Certifies.triad {M : Mat} (hc : Certifies M ε c T) (h : Gauge.Rotation U)
    (e : Axis → Boost.Four) : Certifies (reframe e U M) ε c T := by
  intro N hn
  obtain ⟨N,rfl⟩ := surj (e := e) h N
  have hh : allowed M N ε := by
    rw [allowed,(rotated h _).1] at hn
    simpa only [allowed,Optics.weight,reframe,← map_sub,← sub_mul,← mul_sub,
      Gauge.unmapped,Gauge.power_eq h] using hn
  obtain ⟨h₁,h₂⟩ := hc N hh
  rw [(rotated h _).2.1,(rotated h _).2.2,(rotated h _).2.2,← map_sub,Gauge.norm]
  exact ⟨(map_ne_zero_iff _ (Gauge.parity e).injective).mpr h₁,h₂⟩

end
end Tidal.Precision
