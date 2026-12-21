import Tidal.Projection.Ranks
import Tidal.Projection.Triad

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data
variable {ι : Type} {s : Scale ι} {m n : ι → Mat} {X Y Z' : Z s.K}
  {v : ι → Velocity} {σ : s.K}

variable {e : Axis → Boost.Four} {L : s.K}

theorem estimate_triad (h : Gauge.Rotation U) (e : Axis → Boost.Four) (M : Mat) :
    estimate (reframe e U M) = estimate M := by
  simp only [estimate,large,Dial.fast,Dial.total,Dial.middle,Dial.small,Dial.large,Dial.parity h]
  simp only [reframe,Dial.J,← map_pow,Gauge.unmapped,Gauge.rotate h.ortho,Gauge.power_eq h,
    Gauge.trace,Matrix.trace_mul_cycle,h.ortho,one_mul,norm_div,Gauge.norm]

theorem magnitude_triad (h : Gauge.Rotation U) (e : Axis → Boost.Four) (M : Mat) :
    magnitude (reframe e U M) = magnitude M := by
  rw [magnitude,foot_triad h]
  simp only [magnitude,reframe,Critical.third,← map_pow,Gauge.rotate h.ortho,
    Gauge.trace,Matrix.trace_mul_cycle,h.ortho,one_mul,Gauge.norm]

def residual (M N : Mat) :=
  |estimate N/magnitude M-1| + |magnitude N/magnitude M-1|

theorem Pair.between (h : Pair s m L) :
    ∀ᶠ i in s.u, Between (magnitude (m i)) ∧ Between (estimate (m i)) := by
  have hl := (Read.one s).div (Read.ofNat s 16) (by norm_num)
  have hr := Read.ofNat s 16
  exact ((hl.lt h.exactValue h.range.1).and (h.exactValue.lt hr h.range.2)).and
    ((hl.lt h.inferred h.range.1).and (h.inferred.lt hr h.range.2))

theorem Pair.read (h : Pair s m L) (k : Pair s n L) :
    Read s (fun i => residual (m i) (n i)) 0 := by
  have hL := ((by norm_num : (0:s.K) < 1/16).trans h.range.1).ne'
  simpa only [residual,div_self hL,sub_self,abs_zero,add_zero] using
    (((k.inferred.div h.exactValue hL).sub (Read.one s)).abs.add
      ((k.exactValue.div h.exactValue hL).sub (Read.one s)).abs)

end
end Tidal.Projection
