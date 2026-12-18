import Tidal.Liouville.Population
import Tidal.Liouville.Plane

open Set Filter Topology Real
namespace Tidal.Liouville
noncomputable section
open Turn Particle Particle.Sky MeasureTheory
open scoped Classical ENNReal

/-! The limiting map on both conserved and both transverse
coordinates preserves four-dimensional Lebesgue measure. -/

variable {o w : Orbit} {C s : ℝ}

def transfer (o : Orbit) (c : ℝ) (z : Launch) : Launch := (z.1,limitMap o c z)

theorem from_section (h : Data.Tail w C) (hs : 0 ≤ s) (c : ℝ)
    (ha : ∀ m p, Arrives w m (fun t => path o m p (t+s)) (endpoint o m p)) :
    Continuous (transfer o c) ∧ MeasurePreserving (transfer o c) volume volume := by
  have hc := continuous_limit h hs c ha
  exact ⟨continuous_fst.prodMk hc,(MeasurePreserving.id (volume : Measure Plane)).skew_product
    (g := fun m => endpoint o (label c m)) hc.measurable
    (.of_forall fun m => (uniform_from h (label c m) s (ha _)).preserves_area.map_eq)⟩

theorem volume_preserving (h : Data.Tail o C) (h0 : o.a = 0) (c : ℝ) :
    Continuous (transfer o c) ∧ MeasurePreserving (transfer o c) volume volume :=
  from_section h le_rfl c (fun m p => by simpa using arrival h h0 m p)

end
end Tidal.Liouville
