import Tidal.Passage.Slice

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

/-- The two outer levels use the same coordinate as the spectral survey. -/
def sectionAt (a : Train) (i : ℕ) (x : ℝ) := Zoom.level a i (dir a i*x)
def incoming (a : Train) (i : ℕ) := sectionAt a i (-(dir a i*width a i))
def outgoing (a : Train) (i : ℕ) := sectionAt a i (dir a i*width a i)

namespace Band
variable (h : Band a i)
include h

theorem section_spec (hx : |x| ≤ width a i) : Site a i (sectionAt a i x) ∧
    a.o.s (sectionAt a i x) = x := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := unique h.start h.wide hx
  have hl : ∃ u, u ∈ arc a i ∧ Zoom.coordinate a i u = dir a i*x :=
    ⟨t,ht,by rw [Zoom.coordinate,he]⟩
  rw [sectionAt,Zoom.level,dif_pos hl]
  obtain ⟨hm,hv⟩ := hl.choose_spec
  have hd : dir a i ≠ 0 := by rcases (orientation a i).1 with hs|hs <;> simp [hs]
  have hs : a.o.s hl.choose = x := mul_left_cancel₀ hd hv
  exact ⟨⟨h,hm,by rwa [hs]⟩,hs⟩

theorem left :
    Site a i (incoming a i) ∧ a.o.s (incoming a i) = -(dir a i*width a i) :=
  h.section_spec (by rw [abs_neg,abs_dir,abs_of_pos h.wide])

theorem right :
    Site a i (outgoing a i) ∧ a.o.s (outgoing a i) = dir a i*width a i :=
  h.section_spec (by rw [abs_dir,abs_of_pos h.wide])

theorem edges :
    dir a i*a.o.s (incoming a i) = -width a i ∧
      dir a i*a.o.s (outgoing a i) = width a i := by
  rw [h.left.2,h.right.2]
  rcases (orientation a i).1 with hs|hs <;> simp [hs]

theorem ordered : incoming a i < outgoing a i :=
  Surge.oriented h.left.1.arc h.right.1.arc (by rw [h.edges.1,h.edges.2]; exact neg_lt_self h.wide)

theorem between (ht : t ∈ Icc (incoming a i) (outgoing a i)) : Site a i t := by
  have hl := h.left.1.arc
  have hr := h.right.1.arc
  have hu : t ∈ arc a i := Icc_subset_Icc hl.1 hr.2 ht
  refine ⟨h,hu,?_⟩
  rw [← abs_dir a i,abs_le,← h.edges.1,← h.edges.2]
  exact ⟨rise a i hl hu ht.1,rise a i hu hr ht.2⟩

end Band

end
end Tidal.Passage
