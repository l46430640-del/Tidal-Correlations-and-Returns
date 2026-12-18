import Tidal.Generic.Sections

open Set Filter Topology Real
namespace Tidal.Areal
noncomputable section
open Turn State Flux MeasureTheory
open scoped Classical

/-! Adjoin the time column to a derivative between sections.
Expansion along a single row gives the flux in any coordinates. -/

abbrev Slice := Screen →L[ℝ] State
abbrev Block := Screen →L[ℝ] Screen
def drop : State →L[ℝ] Screen :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

def axis := (Pi.single 0 1 : State)
def column (v : State) (D : Slice) : Tangent :=
  (ContinuousLinearMap.proj 0).smulRight v + D.comp drop

@[simp] theorem drop_axis : drop axis = 0 := by
  ext i
  simp [drop,axis]

@[simp] theorem column_axis (v : State) (D : Slice) : column v D axis = v := by
  simp [column,show axis 0 = 1 by simp [axis]]

theorem drop_unit (i : Fin 4) : drop (Pi.single i.succ 1) = Pi.single i 1 := by
  ext j
  simp [drop,Pi.single_apply]

theorem column_unit (v : State) (D : Slice) (j : Fin 4) :
    column v D (Pi.single j.succ 1) = D (Pi.single j 1) := by
  simp [column,drop_unit]

def minor (i : Fin 5) (D : Slice) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun k j => D (Pi.single j 1) (i.succAbove k)

theorem volume_column (v : State) (D : Slice) (i : Fin 5) (hi : ∀ w, D w i = 0) :
    (column v D).det = (-1)^i.val*v i*(minor i D).det := by
  have h : (mat (column v D)).submatrix i.succAbove (0 : Fin 5).succAbove = minor i D := by
    ext k j
    simp only [Matrix.submatrix_apply,Fin.zero_succAbove,mat_apply,column_unit,minor]
  rw [← mat_det,Matrix.det_succ_row _ i,Finset.sum_eq_single 0,h]
  · rw [mat_apply,show (Pi.single 0 1 : State) = axis from rfl,column_axis]
    simp
  · intro j _ hj
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    simp [mat_apply,column_unit,hi]
  simp

theorem restriction (P : Tangent) (v : State) (D : Slice) (hv : P v = axis) :
    (drop.comp (P.comp D)).det = P.det * (column v D).det := by
  let M := mat (P.comp (column v D))
  have hm : M.submatrix Fin.succ Fin.succ =
      LinearMap.toMatrix' (drop.comp (P.comp D)).toLinearMap := by
    ext i j
    change P (column v D (Pi.single j.succ 1)) i.succ = P (D (Pi.single j 1)) i.succ
    rw [column_unit]
  have h0 (i) : M i 0 = axis i := by
    change P (column v D axis) i = _
    rw [column_axis,hv]
  rw [← det_comp,← mat_det]
  change _ = M.det
  rw [Matrix.det_succ_column_zero,Finset.sum_eq_single 0]
  · simp only [h0,axis,Pi.single_eq_same,Fin.val_zero,pow_zero,one_mul,
      show (0 : Fin 5).succAbove = Fin.succ from funext Fin.zero_succAbove,hm,
      LinearMap.det_toMatrix']
  · intro i _ hi
    simp [h0,axis,hi]
  simp

end
end Tidal.Areal
