import Tidal.AtRest.Terminal
import Tidal.Still.Normal

open Set Filter Topology Metric MeasureTheory
namespace Tidal.AtRest
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Transport
open Pilot (Plane)
open FreeFall (track tangentAt)
open scoped Classical
variable {s : Model} {r : Reference} {o : Orbit} {T t x y z : ℝ} {q p : Plane}
theorem slow (h : Radial s r) (hr : residual s 0 q = 0) :
    Tendsto (fun T => (tangentAt s 0 q T).b/(tangentAt s 0 q T).G) atTop (𝓝 0) :=
  h.observe (μ := 0) (q := q) (f := fun v _ => v.b/v.G)
    (Still.slow (h.flight 0 q) (charges r).1 (charges r).2 (pair h hr) rfl)

theorem cyclic (h : Radial s r) (hT : s.A ≤ T) (q : Plane) :
    (tangentAt s 0 q T).x = 0 ∧ (tangentAt s 0 q T).y = 0 := by
  have he := h.velocity (h.nonneg T) 0 q
  rw [h.earlier hT] at he
  change Particle.velocity r.o (mark r 0) (path s r 0 q) _ = _ at he
  simp [← he,Particle.velocity,Particle.frameAt,Particle.Sky.L,(charges r).1,(charges r).2]

end
end Tidal.AtRest
