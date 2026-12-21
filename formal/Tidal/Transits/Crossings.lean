import Tidal.Transits.Span

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}
open Sheets

def crosses (a : Train) (i : ℕ) (γ : ℝ → ℝ) (b : Bool) (t : ℝ) :=
  face a i b (γ t) t

def hit (a : Train) (γ : ℝ → ℝ) (b : Bool) (i : ℕ) :=
  if h : ∃ t, crosses a i γ b t then h.choose else a.z i

theorem inside (a : Train) (γ : ℝ → ℝ) (b : Bool) (i : ℕ) :
    hit a γ b i ∈ arc a i := by
  unfold hit
  split
  · rename_i h
    exact h.choose_spec.1
  exact contains ..

theorem spec (h : ∃ t, crosses a i γ b t) : crosses a i γ b (hit a γ b i) := by
  rw [hit,dif_pos h]
  exact h.choose_spec

namespace Span
variable (h : Span a i γ δ)
include h

theorem exists_event (hp : present a i b) : ∃ t, crosses a i γ b t := by
  have hc : ContinuousOn (fun t => t-time a i b (γ t)) (arc a i) := by
    intro t ht
    exact continuousWithinAt_id.sub
      ((smooth_time h.test hp (h.clear ht)).continuousAt.comp_continuousWithinAt (h.motion t ht))
  have he := (contains a i).1.trans (contains a i).2
  have hl := (interior h.test hp (h.clear (left_mem_Icc.mpr he)).le).1
  have hr := (interior h.test hp (h.clear (right_mem_Icc.mpr he)).le).2
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc he hc (show 0 ∈ Icc
    (beginAt a i-time a i b (γ (beginAt a i)))
    (crest a i-time a i b (γ (crest a i))) from
      ⟨sub_nonpos.mpr hl.le,sub_nonneg.mpr hr.le⟩)
  exact ⟨t,(face_iff h.test hp (h.clear ht).le).mpr (sub_eq_zero.mp ht')⟩

theorem negative : Pass a i γ (hit a γ false i) :=
  spec (h.exists_event (b := false) ⟨h.late,by simp⟩)

theorem positive (hr : 1/2 < a.r i) : Ended a i γ (hit a γ true i) :=
  spec (h.exists_event (b := true) ⟨h.late,fun _ => hr⟩)

theorem detected (hp : crosses a i γ b t) : present a i b := by
  refine ⟨h.late,?_⟩
  rintro rfl
  obtain ⟨_,_,_,_,hr,_⟩ := (still h.test (h.clear hp.1).le).at_end hp.1 hp.2
  exact hr

theorem represents (ht : t ∈ arc a i) :
    cut b (S (body a γ t)) ↔ present a i b ∧ t = hit a γ b i :=
  ⟨fun hc => ⟨h.detected ⟨ht,hc⟩,h.unique (b := b) ⟨ht,hc⟩ (spec ⟨t,ht,hc⟩)⟩,
    fun ⟨p,he⟩ => he.symm ▸ (spec (h.exists_event p)).2⟩

theorem interior (hp : present a i b) : hit a γ b i ∈ Ioo (beginAt a i) (crest a i) := by
  have hx := (h.clear (inside a γ b i)).le
  exact ((face_iff h.test hp hx).mp (spec (h.exists_event hp))).symm ▸ Sheets.interior h.test hp hx

end Span

end
end Tidal.Transits
