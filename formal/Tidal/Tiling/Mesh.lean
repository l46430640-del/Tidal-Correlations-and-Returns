import Tidal.Collar.Install

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tiling
noncomputable section
open scoped NNReal

open Collar Real
variable {a b w P x y δ A r : ℝ} {N : ℕ}

def site (a w : ℝ) (i : Fin N) := a+(2*i.val+1)*w

def centers (a w P : ℝ) (i : Fin N × ℤ) := site a w i.1 + i.2*P

structure Mesh (a b w : ℝ) (N : ℕ) : Prop where
  count : 0 < N
  width : 0 < w
  length : 2*N*w = b-a

theorem gap (a : ℝ) (hw : 0 < w) {i j : Fin N} (hij : i < j) :
    2*w ≤ site a w j - site a w i := by
  have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  unfold site
  linarith [mul_le_mul_of_nonneg_right he hw.le]

theorem grid (a : ℝ) (N : ℕ) (hw : 0 < w) : Grid w (site (N := N) a w) := by
  refine ⟨hw,fun i j h => ?_⟩
  rcases h.lt_or_gt with hi|hi
  · rw [abs_sub_comm]; exact (gap a hw hi).trans (le_abs_self _)
  exact (gap a hw hi).trans (le_abs_self _)

namespace Mesh
variable (h : Mesh a b w N)
include h

theorem lt : a < b := sub_pos.mp (by
  rw [← h.length]; have := h.width; have := h.count; positivity)

theorem margin (i : Fin N) : a+w ≤ site a w i ∧ site a w i ≤ b-w := by
  have hi : (i.val:ℝ)+1 ≤ N := by exact_mod_cast i.isLt
  have hw := h.width
  unfold site
  constructor
  · linarith [show 0 ≤ (i.val:ℝ)*w by positivity]
  · linarith [h.length,mul_le_mul_of_nonneg_right hi hw.le]

theorem site_mem (i : Fin N) : site a w i ∈ Icc a b :=
  ⟨(le_add_of_nonneg_right h.width.le).trans (h.margin i).1,
    (h.margin i).2.trans (sub_le_self _ h.width.le)⟩

theorem across (hp : b-a ≤ P) {i j : Fin N × ℤ} (hi : i.2 < j.2) :
    2*w ≤ centers a w P j - centers a w P i := by
  have he : (i.2:ℝ)+1 ≤ j.2 := by exact_mod_cast (show i.2+1 ≤ j.2 by omega)
  have hP : 0 ≤ P := (sub_nonneg.mpr h.lt.le).trans hp
  unfold centers
  linarith [mul_le_mul_of_nonneg_right he hP,h.margin i.1,h.margin j.1]

theorem periodic (hp : b-a ≤ P) : Grid w (centers (N := N) a w P) := by
  refine ⟨h.width,fun i j hn => ?_⟩
  rcases lt_trichotomy i.2 j.2 with hi|hi|hi
  · rw [abs_sub_comm]; exact (h.across hp hi).trans (le_abs_self _)
  · simp only [centers,hi,add_sub_add_right_eq_sub]
    exact (grid a N h.width).gap i.1 j.1 (fun e => hn (Prod.ext e hi))
  exact (h.across hp hi).trans (le_abs_self _)

end Mesh

def next (N : ℕ) : (Fin N × ℤ) ≃ (Fin N × ℤ) where
  toFun i := (i.1,i.2+1)
  invFun i := (i.1,i.2-1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)

theorem step (a w P : ℝ) (i : Fin N × ℤ) :
    centers a w P (next N i) = centers a w P i + P := by
  simp [centers,next]; ring

end
end Tidal.Tiling
