import Tidal.Tiling.Mesh

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tiling
noncomputable section
open scoped NNReal

open Collar Real
variable {a b w P x y δ A r : ℝ} {N : ℕ}

def block (a w r : ℝ) (i : Fin N) := Icc (site a w i-r) (site a w i+r)

def islands (a w r : ℝ) (N : ℕ) :=
  ⋃ i ∈ (Finset.univ : Finset (Fin N)), block a w r i

theorem belongs :
    x ∈ islands a w r N ↔ ∃ i : Fin N, |x-site a w i| ≤ r := by
  simp only [islands,mem_iUnion,Finset.mem_univ,exists_prop,true_and,block,mem_Icc,abs_le]
  exact exists_congr fun _ => by constructor <;> intro he <;> constructor <;> linarith

theorem compact (a w r : ℝ) (N : ℕ) : IsCompact (islands a w r N) := by
  simp only [islands,Finset.mem_univ,iUnion_true]
  exact isCompact_iUnion fun _ => isCompact_Icc

namespace Mesh
variable (h : Mesh a b w N)
include h

theorem subset (hr : r ≤ w) : islands a w r N ⊆ Icc a b := by
  intro x hx
  obtain ⟨i,hi⟩ := belongs.mp hx
  rw [abs_le] at hi
  exact ⟨by linarith [h.margin i],by linarith [h.margin i]⟩

theorem measure (hr : 0 ≤ r) (hu : r < w) :
    volume.real (islands a w r N) = 2*N*r := by
  have hd : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint (block a w r) := by
    refine fun i _ j _ he => Set.disjoint_left.mpr ?_
    intro x hi hj
    have h₁ : |site a w i-x| ≤ r := abs_le.mpr (by
      rw [block,mem_Icc] at hi; constructor <;> linarith)
    have h₂ : |x-site a w j| ≤ r := abs_le.mpr (by
      rw [block,mem_Icc] at hj; constructor <;> linarith)
    linarith [((grid a N h.width).gap i j he).trans (abs_sub_le _ x _)]
  unfold islands
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Icc)
    (fun _ _ => isCompact_Icc.measure_lt_top.ne)]
  have he (i : Fin N) : volume.real (block a w r i) = 2*r := by
    unfold block
    rw [volume_real_Icc_of_le (by linarith)]; ring
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem loss (hr : 0 ≤ r) (hu : r < w) :
    volume.real (Icc a b \ islands a w r N) = 2*N*(w-r) := by
  rw [measureReal_sdiff (h.subset hu.le) (compact ..).measurableSet isCompact_Icc.measure_lt_top.ne,
    volume_real_Icc_of_le h.lt.le,h.measure hr hu,← h.length,mul_sub]

theorem collars {d : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ) (hr : 2*d ≤ (1-δ)*w) :
    volume.real (Icc a b \ islands a w ((1-δ)*w-2*d) N) = (b-a)*(δ+2*d/w) := by
  have hw := h.width
  rw [h.loss (sub_nonneg.mpr hr) (by nlinarith),← h.length]
  field_simp; ring

end Mesh

theorem buffer {z d : ℝ} (hx : |x-z| ≤ (1-δ)*w-2*d) (hy : |y-x| ≤ d) :
    |y-z| + d ≤ (1-δ)*w := by linarith [abs_sub_le y x z]

end
end Tidal.Tiling
