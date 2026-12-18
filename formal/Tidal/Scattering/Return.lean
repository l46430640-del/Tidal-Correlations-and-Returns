import Tidal.Scattering.Full
import Tidal.Generic.Population
import Tidal.Liouville.Inverse

open Set Filter Topology Real
namespace Tidal.Scattering
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness MeasureTheory
open scoped Classical

/-! Phase-space scattering for initial data on a good section
and, by translation, almost every original regular radial datum. -/

variable {o : Orbit} {C : ℝ}

theorem reversible (h : Data.Tail o C) (h0 : o.a = 0) (c : ℝ) : Reversible o c := by
  have ht := Terminal.of_tail h h0
  obtain ⟨hc,hv⟩ := volume_preserving h h0 (polar o c)
  obtain ⟨e,he⟩ := joint_inverse hc (fun a => by
    obtain ⟨e,he,_⟩ := (Liouville.uniform h h0 a).inverse (ht.faithful a)
    exact ⟨e,he⟩)
  exact lift ht e he (by rwa [he])

theorem regular_slice (h : Generic.Survey o C) (c : ℝ) : Reversible o c := by
  obtain ⟨hc,hv⟩ := h.momentum_volume (polar o c)
  obtain ⟨e,he⟩ := joint_inverse hc (fun a => by
    obtain ⟨e,he,_⟩ := h.plane a
    exact ⟨e,he⟩)
  exact lift h.settlement e he (by rwa [he])

end
end Tidal.Scattering
