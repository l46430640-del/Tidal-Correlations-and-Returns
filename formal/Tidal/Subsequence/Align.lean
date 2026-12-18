import Tidal.Subsequence.Path

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

variable {n m : ℕ} {p : Pair} {f g : ℕ → ℕ}

theorem fits_indices {s : Finset ℕ} (hs : s ⊆ Finset.range n) : Fits n s.card (indices n s) := by
  refine ⟨inc hs,fun i hi => ?_⟩
  rw [indices,dif_pos hi]
  exact Finset.mem_range.mp (hs (s.orderEmbOfFin_mem rfl _))

theorem Fits.sub {s : Finset ℕ} (hf : Fits n m f) (hs : s ⊆ Finset.range m) :
    Fits n s.card (f ∘ indices m s) :=
  ⟨hf.1.comp (inc hs),fun i hi => hf.2 _ ((fits_indices hs).2 i hi)⟩

theorem salvage (p : Pair) (hf : Fits n m f) (hg : Fits n m g) :
    (m:ℝ) ≤ longest n p + ∑ i ∈ Finset.range m, mismatch (moves (f i) (g i) p) := by
  let s := (Finset.range m).filter fun i => letter p.1 (f i) = letter p.2 (g i)
  have hs : s ⊆ Finset.range m := Finset.filter_subset ..
  have hm : Matches p n s.card := by
    refine ⟨_,_,hf.sub hs,hg.sub hs,fun i hi => ?_⟩
    simp only [Function.comp_apply, indices,dif_pos hi]
    exact (Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl ⟨i,hi⟩)).2
  suffices (s.card:ℝ) = ∑ i ∈ Finset.range m, (1-mismatch (moves (f i) (g i) p)) by
    rw [Finset.sum_sub_distrib] at this
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at this
    linarith only [this, Nat.cast_le (α := ℝ) |>.mpr hm.le]
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mismatch,moves,letter,Prod.map]
  grind

theorem Fits.realize (hf : Fits n m f) :
    ∃ s ⊆ Finset.range n, s.card = m ∧ ∀ i < m, indices n s i = f i := by
  let s := (Finset.range m).image f
  have hc : s.card = m := (Finset.card_image_of_injective _ hf.1.injective).trans
    (Finset.card_range _)
  refine ⟨s,?_,hc,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hf.2 _ (Finset.mem_range.mp hj))
  have he : (fun j : Fin s.card => f j) = s.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique _ (fun j => Finset.mem_image.mpr
      ⟨j,Finset.mem_range.mpr (by simpa [hc] using j.isLt),rfl⟩) (fun _ _ hij => hf.1 hij)
  intro i hi
  have h : i < s.card := by rwa [hc]
  rw [indices,dif_pos h]
  exact (congrFun he ⟨i,h⟩).symm

theorem realize_match (h : Matches p n m) :
    ∃ s ⊆ Finset.range n, ∃ t ⊆ Finset.range n, s.card = m ∧ t.card = m ∧
      ∀ i < m, letter p.1 (indices n s i) = letter p.2 (indices n t i) := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  obtain ⟨s,hs,cs,hf⟩ := hf.realize
  obtain ⟨t,ht,ct,hg⟩ := hg.realize
  refine ⟨s,hs,t,ht,cs,ct,fun i hi => ?_⟩
  rw [hf i hi,hg i hi]
  exact he i hi

theorem exact_price {s t : Finset ℕ} (hs : s ⊆ Finset.range n) (ht : t ⊆ Finset.range n)
    (he : s.card = t.card) (hp : ∀ i < s.card,
      letter p.1 (indices n s i) = letter p.2 (indices n t i)) : erased n p ≤ n-s.card := by
  have hm : Matches p n s.card :=
    ⟨_,_,fits_indices hs,show Fits n s.card (indices n t) by rw [he]; exact fits_indices ht,hp⟩
  exact Nat.sub_le_sub_left hm.le _

theorem with_errors {s t : Finset ℕ} (hs : s ⊆ Finset.range n) (ht : t ⊆ Finset.range n)
    (he : s.card = t.card) (p : Pair) :
    cost n p ≤ (n:ℝ)-s.card+matched mismatch p n s t := by
  have hf : Fits n s.card (indices n t) := by rw [he]; exact fits_indices ht
  have hh : (s.card:ℝ) ≤ longest n p + matched mismatch p n s t :=
    salvage p (fits_indices hs) hf
  rw [cost_eq]
  linarith only [hh]

end
end Tidal.Subsequence
