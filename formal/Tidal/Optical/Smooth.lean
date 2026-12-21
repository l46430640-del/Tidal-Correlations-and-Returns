import Tidal.Optical.Finite
import Tidal.Optical.Arrive
import Tidal.Volterra.Backward

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

variable {l : ℝ}

namespace Travel
variable (h : Travel o l)
include h

omit h in
theorem identity : Schedule id (fun _ => 1) :=
  ⟨rfl,fun _ ht => ht,fun t _ => hasDerivAt_id t,continuousOn_const,fun _ _ => one_pos⟩

/-- No decay lower bound on the area lapse is needed on this open set. -/
theorem through (g : FinalGauge o c) {z : Space} (hz : mechanical g (land g z) ≠ 0) :
    Through (fraction o l id) (phase o c) (time o c) (land g) (duration o c) z ∧
      Exact form (land g) (duration o c) z :=
  (evolution h.zero identity h.positive c).terminal (clock h.zero identity h.positive h.limit)
    (profile_limit g l) (h.tends g) (h.stops c) ((regular_iff g l _).mpr hz)

theorem recover (g : FinalGauge o c) {z w : Space}
    (hz : mechanical g (land g z) ≠ 0) (he : land g z = land g w) : z = w :=
  (evolution h.zero identity h.positive c).unique (clock h.zero identity h.positive h.limit)
    (profile_limit g l) (h.tends g) ((regular_iff g l _).mpr hz) he

end Travel

end
end Tidal.Optical
