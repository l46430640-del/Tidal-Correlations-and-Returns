import Tidal.Percentile.Law

open Set Filter Topology Real
namespace Tidal.Percentile
noncomputable section
open scoped Classical

/-! Rank the heights in descending order, including ties. Neither the
calibration nor the other record is used in either sort. -/

def position (I : Finset ℕ) (A : ℕ → ℝ) (i : ℕ) :=
  rate I fun j => A i ≤ A j

def Orders (X A : ℕ → ℝ) :=
  ∀ i j, X j ≤ X i ↔ A i ≤ A j

variable {w r : ℝ} {I : Finset ℕ} {X Y A B : ℕ → ℝ}

theorem Fits.positions (h : Fits w r I X Y) (hw : w ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (hi : 0 < (I.card:ℝ))
    (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) (hy : ∀ i, Y i ∈ Icc (0:ℝ) 1)
    (ha : Orders X A) (hb : Orders Y B) :
    Fits w (3*r) I (position I A) (position I B) := by
  rw [show 3*r = r+2*r+0 by ring]
  refine h.transfer hw (Finset.Subset.refl _) (Finset.Subset.refl _) le_rfl le_rfl hi
    (by simp) hr ?_ ?_
  · intro i _
    have he : joint I X Y (X i) 1 = position I A i := by
      simp only [joint,position,(hy _).2,and_true,ha i]
    have ht := h (X i) 1
    rwa [left,cap_id (hx i),he,abs_sub_comm] at ht
  intro i _
  have he : joint I X Y 1 (Y i) = position I B i := by
    simp only [joint,position,(hx _).2,true_and,hb i]
  have ht := h 1 (Y i)
  rwa [right,cap_id (hy i),he,abs_sub_comm] at ht

def overlap (I : Finset ℕ) (A B : ℕ → ℝ) (s t : ℝ) :=
  4 * (joint I (position I A) (position I B) s t - s*t)

theorem surplus (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ min s t - s*t ∧ min s t - s*t ≤ 1/4 := by
  refine ⟨sub_nonneg.mpr (le_min (mul_le_of_le_one_right hs.1 ht.2)
    (mul_le_of_le_one_left ht.1 hs.2)),?_⟩
  rcases le_total s t with he|he
  · rw [min_eq_left he]; nlinarith only [sq_nonneg (s-1/2),mul_le_mul_of_nonneg_left he hs.1]
  rw [min_eq_right he]; nlinarith only [sq_nonneg (t-1/2),mul_le_mul_of_nonneg_right he ht.1]

theorem best (h : Fits w r I (position I A) (position I B)) (hw : w ∈ Icc (0:ℝ) 1) :
    |overlap I A B (1/2) (1/2)-(1-w)| ≤ 4*r ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |overlap I A B s t| ≤ 1-w+4*r := by
  have a : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have b := h (1/2) (1/2)
  rw [law,cap_id a,min_self] at b
  refine ⟨?_,fun s hs t ht => ?_⟩
  · unfold overlap
    rw [abs_le] at b ⊢
    constructor <;> linarith
  have c := h s t
  rw [law,cap_id hs,cap_id ht] at c
  obtain ⟨hd,he⟩ := surplus s t hs ht
  have hp := sub_nonneg.mpr hw.2
  unfold overlap
  rw [abs_le] at c ⊢
  constructor <;> linarith [mul_nonneg hp hd,mul_le_mul_of_nonneg_left he hp]

end
end Tidal.Percentile
