import Tidal.Areal.Sections

open Set Filter Topology Real
namespace Tidal.Areal
noncomputable section
open Turn State Flux MeasureTheory
open scoped Classical

/-! Derivative of a flow including its running time. The first
column is carried exactly by the variational equation. -/

variable {x : State} {t : ℝ} {J : Tangent} {D : State × ℝ →L[ℝ] State}

theorem carry (ht : 0 ≤ t) (hj : HasFDerivAt (flow t) J x) :
    J (field x) = field (flow t x) := by
  have h0 := dflow x (le_refl 0)
  rw [flow_zero] at h0
  have hd : HasDerivAt (fun s => flow t (flow s x)) (J (field x)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := flow t) (l' := J) (f := fun s => flow s x) 0 (by rwa [flow_zero]) h0
  have he : HasDerivWithinAt (fun s => flow (t+s) x) (J (field x)) (Ici 0) 0 :=
    hd.hasDerivWithinAt.congr (fun s hs => flow_add x ht hs) (flow_add x ht le_rfl)
  have hh := (dflow x (add_nonneg ht (le_refl 0))).comp_const_add t 0
  rw [add_zero] at hh
  exact (he.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hh.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _))

theorem track_deriv (ht : 0 ≤ t) (hj : HasFDerivAt (flow t) J x)
    (hd : HasStrictFDerivAt track D (x,t)) (v : State) (s : ℝ) :
    D (v,s) = J (s • field x + v) := by
  have ha := hd.comp x ((hasStrictFDerivAt_id (𝕜 := ℝ) x).prodMk (hasStrictFDerivAt_const t x))
  have h₁ : D (v,0) = J v :=
    congrArg (fun f : Tangent => f v) (ha.hasFDerivAt.unique hj)
  have h₂ : D (0,1) = field (flow t x) :=
    (hd.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))).unique (dflow x ht)
  rw [show (v,s) = s • ((0,1) : State × ℝ) + (v,0) by simp, map_add,map_smul,h₁,h₂,
    map_add,map_smul,carry ht hj]

def tube (α : Screen → State) (z : State) := flow (z 0) (α (drop z))

theorem tube_deriv {α : Screen → State} {z : State} {L : Slice}
    (ht : 0 < z 0) (h : HasStrictFDerivAt α L (drop z)) :
    ∃ P : Tangent, HasStrictFDerivAt (tube α) P z ∧ P axis = field (tube α z) ∧
      P.det = (column (field (α (drop z))) L).det := by
  obtain ⟨⟨J,hJ,hj⟩,D,hd⟩ := regular (α (drop z)) ht
  refine ⟨J.comp (column (field (α (drop z))) L),?_,?_,?_⟩
  · have he := hd.comp z ((h.comp z drop.hasStrictFDerivAt).prodMk (hasStrictFDerivAt_apply 0 z))
    have eq : J.comp (column (field (α (drop z))) L) =
        D.comp ((L.comp drop).prod (ContinuousLinearMap.proj 0)) :=
      ContinuousLinearMap.ext fun v =>
        (track_deriv ht.le hJ.hasFDerivAt hd (L (drop v)) (v 0)).symm
    rw [eq]
    exact he
  · rw [ContinuousLinearMap.comp_apply,column_axis,carry ht.le hJ.hasFDerivAt]
    rfl
  rw [det_comp,hj,one_mul]

end
end Tidal.Areal
