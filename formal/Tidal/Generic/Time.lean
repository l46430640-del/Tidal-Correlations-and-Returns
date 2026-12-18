import Tidal.Generic.Shift

open Set Filter Topology Real
namespace Tidal.Generic
noncomputable section
open Turn Turn.State Flux Selection Pulse Letter BianchiIX MeasureTheory
open scoped Classical ENNReal

open Particle Particle.Sky
variable {o w : Orbit} {s : ℝ} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t C : ℝ} {p : Plane} {m : Mark}

def shift {Y : Type} (t : ℝ) (f : ℝ → Y) := fun s => f (s+t)

theorem unshift {Y : Type} {f : ℝ → Y} {l : Filter Y}
    (h : Tendsto (shift t f) atTop l) : Tendsto f atTop l := by
  have ht := h.comp (tendsto_atTop_add_const_right atTop (-t) tendsto_id)
  simpa [Function.comp_def,shift] using ht

namespace Later
variable (h : Later o w t)
include h

theorem elapsed (hv : Geodesic o θ v) (hs : 0 ≤ s) :
    proper o θ v (s+t) = proper w (shift t θ) (shift t v) s + proper o θ v t := by
  let f := shift t (proper o θ v)
  let g := proper w (shift t θ) (shift t v)
  have hd (r : ℝ) (hr : r ∈ Icc 0 s) :
      ∃ d : ℝ, HasDerivAt f d r ∧ HasDerivAt g d r := by
    refine ⟨_,?_,(h.geodesic hv).dproper hr.1⟩
    have he := (hv.dproper (add_nonneg hr.1 h.time)).comp_add_const r t
    rw [rate,← h.lapse hr.1] at he
    exact he
  have he : f s - f 0 = g s - g 0 :=
    le_antisymm (deriv_compare hs fun r hr => by
      obtain ⟨d,hf,hg⟩ := hd _ hr; exact ⟨d,d,hf,hg,le_rfl⟩)
      (deriv_compare hs fun r hr => by
        obtain ⟨d,hf,hg⟩ := hd _ hr; exact ⟨d,d,hg,hf,le_rfl⟩)
  have h0 : g 0 = 0 := by simp [g,proper,Frame.primitive]
  rw [h0,sub_zero] at he
  simpa only [f,shift,zero_add] using (sub_eq_iff_eq_add.mp he)

theorem stop (ht : Data.Tail w C) (hv : Geodesic o θ v) :
    Tendsto (proper o θ v) atTop
      (𝓝 (Duration.stop w (shift t θ) (shift t v)+proper o θ v t)) := by
  apply unshift (t := t)
  exact ((Duration.finishes ht (h.geodesic hv)).1.add_const _).congr'
    ((eventually_ge_atTop (0:ℝ)).mono fun _ hs => (h.elapsed hv hs).symm)

theorem balance (ht : Data.Tail w C) (hv : Geodesic o θ v) (hs : 0 ≤ s) :
    Duration.left w (shift t θ) (shift t v) s = Duration.left o θ v (s+t) := by
  rw [Duration.left,Duration.left,h.elapsed hv hs,
    show Duration.stop o θ v = _ from (h.stop ht hv).limUnder_eq,add_sub_add_right_eq_sub]

theorem matrix (hs : 0 ≤ s) :
    Instant.matrix w (shift t θ) (shift t v) s = Instant.matrix o θ v (s+t) := by
  rw [Instant.matrix,h.pose hs,h.lapse hs]; rfl

end Later

end
end Tidal.Generic
