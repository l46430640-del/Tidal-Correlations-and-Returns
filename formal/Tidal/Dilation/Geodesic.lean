import Tidal.Dilation.Tides
import Tidal.Focus.Observers
import Tidal.FreeFall.Lift

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Dilation
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame Quadrature
open scoped ContDiff Classical

variable {s m : Model} {a b c d k t x y : ℝ} {p : Point} {u v : Frame.Vector}

open FreeFall
variable {α : ℝ → ℝ} {w : ℝ → Particle.Velocity}

namespace Related
variable (h : Related s m k)
include h

theorem parallel (t : ℝ) :
    Parallel m α w t ↔ Parallel s α w t := by
  simp only [Parallel,h.rates,h.same]

theorem geodesic (ha : m.A = s.A) :
    Geodesic m α w ↔ Geodesic s α w := by
  simp only [Geodesic,h.parallel,ha]

theorem rate (t : ℝ) : k*FreeFall.rate m α w t = FreeFall.rate s α w t := by
  rw [FreeFall.rate,← mul_div_assoc,h.lapse]
  rfl

theorem elapsed (ha : m.A = s.A) (t : ℝ) :
    k*FreeFall.elapsed m α w t = FreeFall.elapsed s α w t := by
  simp only [FreeFall.elapsed,Frame.primitive,ha,← intervalIntegral.integral_const_mul,h.rate]

theorem remaining (ha : m.A = s.A) (hg : Geodesic s α w) (t : ℝ) :
    k*FreeFall.left m α w t = FreeFall.left s α w t := by
  obtain ⟨_,_,_,_,_,ht⟩ := Focus.observers m le_rfl
  have he := (ht α w ((h.geodesic ha).mpr hg)).1.const_mul k
  have hs := he.congr' (.of_forall fun t => h.elapsed (α := α) (w := w) ha t)
  rw [FreeFall.left,FreeFall.left,hs.limUnder_eq,mul_sub,h.elapsed ha]

end Related

end
end Tidal.Dilation
