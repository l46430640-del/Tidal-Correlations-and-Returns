import Tidal.MotionPeak.Uniform
import Tidal.MotionPeak.Extremum
import Tidal.MotionPeak.Speed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

variable {w : ℝ → ℝ} {B r y : ℝ}

theorem segment (hr : r ∈ arc a i) (hy : y ∈ arc a i)
    (hl : middle a i r) (hu : middle a i y) (ht : t ∈ Icc r y) :
    t ∈ arc a i ∧ middle a i t := by
  have hh : t ∈ arc a i := Icc_subset_Icc hr.1 hy.2 ht
  refine ⟨hh,?_⟩
  unfold middle at hl hu ⊢
  rw [← Surge.abs_dir a i,abs_le] at hl hu ⊢
  exact ⟨hl.1.trans (rise a i hr hh ht.1),(rise a i hh hy ht.2).trans hu.2⟩

structure Walk (a : Train) (i : ℕ) (C δ B : ℝ) (γ w : ℝ → ℝ) : Prop extends Safe a i C δ B where
  off : ∀ t ∈ arc a i, δ ≤ |sin (γ t)|
  track : ∀ t, beginAt a i ≤ t → HasDerivAt γ (a.o.R t*w t) t
  slow : ∀ t ∈ arc a i, |w t| ≤ 1
  bend : ∀ t ∈ arc a i, ∃ d, HasDerivAt w d t ∧ |d| ≤ B

theorem fall (h : Safe a i C δ 96) (hs : ∀ t ∈ arc a i, δ ≤ |sin (γ t)|)
    (g : Geodesic a.o γ u) : Walk a i C δ 96 γ (transverse u) :=
  ⟨h,hs,fun _ ht => g.angle _ (g.zero.ge.trans (((a.starts _).trans (left a i).1).trans ht)),
    fun _ ht => slow g (g.zero.ge.trans (active ht)),
    fun _ ht => speed h.control.tail g (g.zero.ge.trans (active ht))⟩

namespace Walk
variable (h : Walk a i C δ B γ w)
include h

theorem derivative (ht : t ∈ arc a i) :
    HasDerivAt (length a.o γ) (-reading a.o γ w t*length a.o γ t/2) t :=
  first (active ht) (h.track _ ht.1)

theorem interior (ht : t ∈ arc a i) (hm : IsLocalMax (length a.o γ) t) : middle a i t := by
  obtain ⟨d,hd,hb⟩ := h.bend _ ht
  have hu := h.point _ ht _ (h.off _ ht) _ _ (h.slow _ ht) hb
  by_contra hx
  rw [test,if_neg hx] at hu
  exact (hu.2 (stationary (active ht) (h.track _ ht.1) hm)).not_ge
    (necessary (active ht) (fun _ hh => h.track _ (ht.1.trans hh)) hd hm)

theorem crosses (ht : t ∈ arc a i) (hc : middle a i t) (hz : reading a.o γ w t = 0) :
    Window a i t C ∧ Up (reading a.o γ w) t := by
  obtain ⟨d,hd,hb⟩ := h.bend _ ht
  have hu := h.point _ ht _ (h.off _ ht) _ _ (h.slow _ ht) hb
  rw [test,if_pos hc] at hu
  exact ⟨(hu hz).1,_,(hu hz).2,second (active ht) (h.track _ ht.1) hd⟩

theorem unique (hr : r ∈ arc a i) (hy : y ∈ arc a i)
    (hl : middle a i r) (hu : middle a i y)
    (hf : reading a.o γ w r = 0) (hg : reading a.o γ w y = 0) : r = y := by
  have aux (r y : ℝ) (hr : r ∈ arc a i) (hy : y ∈ arc a i)
      (hl : middle a i r) (hu : middle a i y)
      (hf : reading a.o γ w r = 0) (hg : reading a.o γ w y = 0) (hh : r < y) : False := by
    have he : Ascends (reading a.o γ w) 0 r y := by
      constructor
      · intro t ht
        have ht' := (segment hr hy hl hu ht).1
        obtain ⟨d,hd,_⟩ := h.bend _ ht'
        exact (second (active ht') (h.track _ ht'.1) hd).continuousAt.continuousWithinAt
      intro t ht hz
      obtain ⟨ht',hc⟩ := segment hr hy hl hu ht
      exact (h.crosses ht' hc hz).2
    exact hg.not_gt (he.forward (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le) hh hf.ge)
  exact le_antisymm (le_of_not_gt (aux y r hy hr hu hl hg hf))
    (le_of_not_gt (aux r y hr hy hl hu hf hg))

end Walk

end
end Tidal.MotionPeak
