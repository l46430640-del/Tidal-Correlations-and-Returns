import Tidal.Optical.Smooth
import Tidal.Optical.Volume

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

variable {l : ℝ}

def free (g : FinalGauge o c) := {z | mechanical g z ≠ 0}

theorem open_free (g : FinalGauge o c) : IsOpen (free g) :=
  isOpen_ne_fun (by unfold mechanical FinalGauge.first; fun_prop) continuous_const

namespace Travel
variable (h : Travel o l)
include h

def source (h : Travel o l) (g : FinalGauge o c) := Function.surjInv (h.onto g)

theorem right (g : FinalGauge o c) (w : Space) : land g (h.source g w) = w :=
  Function.surjInv_eq (h.onto g) w

theorem inverse (g : FinalGauge o c) {z : Space} (hz : land g z ∈ free g) :
    h.source g (land g z) = z := (h.recover g hz (h.right g _).symm).symm

theorem inverse_smooth (g : FinalGauge o c) {w : Space} (hw : w ∈ free g) :
    ContDiffAt ℝ ∞ (h.source g) w := by
  let z := h.source g w
  have he : land g z = w := h.right g w
  have hs := (h.through g (z := z) (he.symm ▸ hw : land g z ∈ free g)).2
  obtain ⟨r,_,hr,hi⟩ := invert hs.smooth (hs.regular full)
  rw [he] at hr hi
  apply hr.congr_of_eventuallyEq
  filter_upwards [hi,(open_free g).mem_nhds hw] with y hy hp
  exact h.recover g (z := h.source g y) ((h.right g y).symm ▸ hp : land g _ ∈ free g)
    ((h.right g y).trans hy.symm)

theorem inverse_uniform (g : FinalGauge o c) {F : ℝ → Space → Space}
    (hf : ∀ t ≥ 0, ∀ y, phase o c (F t y) t = y)
    {K : Set Space} (hk : IsCompact K) (hs : K ⊆ free g) :
    TendstoUniformlyOn F (h.source g) atTop K :=
  h.inverse_on g (open_free g) (fun _ hw =>
    (h.inverse_smooth g hw).continuousAt.continuousWithinAt)
    (fun _ => h.inverse g) hf hk hs

end Travel

end
end Tidal.Optical
