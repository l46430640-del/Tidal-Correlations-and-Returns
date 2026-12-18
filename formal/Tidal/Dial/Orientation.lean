import Tidal.Dial.Still

open Set Filter Topology Real
namespace Tidal.Dial
noncomputable section
open scoped Matrix Classical
open Tides Spectral Optics Residue Tidal.Frame Particle

variable {M U : Mat} {e : Axis → Boost.Four}
open Tidal.Precision

theorem parity (h : Gauge.Rotation U) (M : Mat) :
    radii (reframe e U M) = radii M := by
  have hi : I (reframe e U M) = Gauge.parity e (I M) := by
    simp only [reframe,I,← map_pow,Gauge.trace,Gauge.rotate h.ortho,Matrix.trace_mul_cycle,
      h.ortho,one_mul,map_div₀,map_ofNat]
  have hj : J (reframe e U M) = Gauge.parity e (J M) := by
    simp only [reframe,J,← map_pow,Gauge.trace,Gauge.rotate h.ortho,Matrix.trace_mul_cycle,
      h.ortho,one_mul,map_div₀,map_ofNat]
  have he (z : ℂ) : Root (I (reframe e U M)) (J (reframe e U M)) (Gauge.parity e z) ↔
      Root (I M) (J M) z := by
    rw [Root,hi,hj,← map_pow,← map_mul,← map_sub,← map_sub,
      map_eq_zero_iff _ (Gauge.parity e).injective,Root]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨Gauge.parity e z,(he _).mp ?_,by simp only [Gauge.norm]⟩
    rwa [Gauge.equiv]
  rintro ⟨z,hz,rfl⟩
  exact ⟨Gauge.parity e z,(he _).mpr hz,by simp only [Gauge.norm]⟩

theorem triad (h : Gauge.Rotation U) (M : Mat) :
    q (reframe e U M) = q M ∧ time (reframe e U M) = time M ∧
    (fast (reframe e U M) ↔ fast M) := by
  simp only [q,time,tilt,fast,length,clock,rate,width,axis,position,radius,fraction,total,
    middle,small,large,parity h]
  simp only [reframe,J,← map_pow,Gauge.unmapped,Gauge.rotate h.ortho,Gauge.power_eq h,
    Gauge.trace,Matrix.trace_mul_cycle,h.ortho,one_mul,norm_div,Gauge.norm,and_self]

theorem back (h : Gauge.Rotation U) (M N : Mat) :
    ∃ D, Optics.weight (M-D) = Optics.weight (reframe e U M-N) ∧
      q N = q D ∧ time N = time D ∧ (fast N ↔ fast D) := by
  obtain ⟨D,rfl⟩ := surj (e := e) h N
  refine ⟨D,?_,triad h _⟩
  simp only [Optics.weight,reframe,← map_sub,← sub_mul,← mul_sub,Gauge.unmapped,Gauge.power_eq h]

end
end Tidal.Dial
