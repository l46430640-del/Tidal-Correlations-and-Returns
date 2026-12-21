import Tidal.Isolation.Pencil
import Tidal.Generic.Excerpt
import Tidal.Science.Ages

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Isolation
noncomputable section
open scoped NNReal

open scoped Classical ContDiff
open Volterra
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Real Turn Turn.State Tidal.Frame Particle Tides
variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {t : ℝ}

open Generic
variable {A C d y : ℝ} {b : Letter.Logbook A C y}

theorem measured (h : Geodesic o γ u) : Regular (Generic.index o γ u) := by
  apply (signal h.zero (angle h)).congr
  intro t ht
  have hs := h.zero.le.trans ht
  exact Boost.index (h.unit _ ht) (pose_valid hs _) (lapse_pos hs _)

theorem transverse {f : ℝ → ℝ} {w : ℝ} (h : Regular f)
    (ht : 0 < t) (hw : w ≠ 0) (hd : HasDerivAt f w t) (T : ℝ) :
    {s ∈ Icc 0 T | f s = 0}.Finite := by
  apply finite h
  by_contra! hh
  exact hw (hd.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    ((eventually_gt_nhds ht).mono fun s hs => hh _ hs.le)))

theorem crossings (h : Excerpt o γ u d b) (T : ℝ) :
    {t ∈ Icc 0 T | (Generic.index o γ u t).im = 0}.Finite := by
  have he := (h.marker (le_add_of_nonneg_left (b.bit_pos 0).le)).mpr ⟨0,rfl⟩
  have ht := add_pos_of_pos_of_nonneg (b.bit_pos 0) h.starts.time
  obtain ⟨w,hw,hd⟩ := h.transverse (le_add_of_nonneg_left (b.bit_pos 0).le) ht (Or.inr he)
  exact transverse (f := fun t => (Generic.index o γ u t).im)
    (Complex.imCLM.contDiff.comp_contDiffOn (measured h.geodesic)) ht hw hd T

theorem contacts (h : Geodesic o γ u) (T : ℝ) :
    {t ∈ Icc 0 T | (Generic.index o γ u t).im = 0 ∧
      ∃ w ≠ 0, HasDerivAt (fun s => (Generic.index o γ u s).im) w t}.Finite := by
  let f := fun t => (Generic.index o γ u t).im
  by_cases hx : ∃ t > 0, ∃ w ≠ 0, HasDerivAt f w t
  · obtain ⟨_,ht,_,hw,hd⟩ := hx
    exact (transverse (Complex.imCLM.contDiff.comp_contDiffOn (measured h)) ht hw hd T).subset
      (fun _ hh => ⟨hh.1,hh.2.1⟩)
  apply (finite_singleton (0:ℝ)).subset
  exact fun t ht => (ht.1.1.eq_or_lt.resolve_right (fun hp => hx ⟨t,hp,ht.2.2⟩)).symm

end
end Tidal.Isolation
