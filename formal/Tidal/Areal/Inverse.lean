import Tidal.Areal.Flow

open Set Filter Topology Real
namespace Tidal.Areal
noncomputable section
open Turn State Flux MeasureTheory
open scoped Classical

/-! A local inverse with the same unit Jacobian. -/

theorem inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {f : E → E} {x : E} {D : E →L[ℝ] E}
    (hd : HasStrictFDerivAt f D x) (he : D.det = 1) :
    ∃ (g : E → E) (J : E →L[ℝ] E), HasStrictFDerivAt g J (f x) ∧ J.det = 1 ∧
      (∀ v, J (D v) = v) ∧ g (f x) = x ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  have hu : IsUnit (LinearMap.det D.toLinearMap) := isUnit_iff_ne_zero.mpr (show D.det ≠ 0 by rw [he]; exact one_ne_zero)
  let e := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have eq (v) : e v = D v := LinearMap.equivOfIsUnitDet_apply hu v
  have eq' : (e : E →L[ℝ] E) = D := ContinuousLinearMap.ext eq
  have h : HasStrictFDerivAt f (e : E →L[ℝ] E) x := eq'.symm ▸ hd
  have ei (v) : e.symm (D v) = v := by rw [← eq,e.symm_apply_apply]
  refine ⟨_,_,h.to_localInverse,?_,ei,h.localInverse_apply_image,
    h.eventually_right_inverse⟩
  have hh : (e.symm : E →L[ℝ] E).toLinearMap.comp D.toLinearMap = LinearMap.id :=
    LinearMap.ext ei
  have hh' := congrArg LinearMap.det hh
  rw [LinearMap.det_comp,show LinearMap.det D.toLinearMap = 1 from he,
    mul_one,LinearMap.det_id] at hh'
  exact hh'

open Tidal.Generic

def allowed := {z : State | 0 < z 0 ∧ 0 < drop z 2}
def fromSlice (A : ℝ) := tube (initial A)
def accessible (A : ℝ) := fromSlice A '' allowed
def recover (A : ℝ) (y : State) := Function.invFunOn (fromSlice A) allowed y

theorem open_allowed : IsOpen allowed :=
  (isOpen_lt continuous_const (continuous_apply _)).inter
    (isOpen_lt continuous_const ((continuous_apply _).comp drop.continuous))

variable {A : ℝ} {z y : State}

theorem derivative (A : ℝ) (h : z ∈ allowed) :
    ∃ D : Tangent, HasStrictFDerivAt (fromSlice A) D z ∧ D axis = field (fromSlice A z) ∧
      D.det = 1 := by
  obtain ⟨D,hd,ha,he⟩ := tube_deriv h.1 (init_deriv (A := A) h.2)
  exact ⟨D,hd,ha,he.trans (init_det h.2 A)⟩

theorem increasing (x : State) : StrictMonoOn (fun t => flow t x 0) (Ici 0) := by
  have hd (s) (hs : s ∈ Ici (0:ℝ)) := hasDerivAt_pi.mp (dflow x hs) 0
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun s hs =>
    (hd s hs).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [(hd s (interior_subset hs)).deriv]
  exact exp_pos _

theorem time_le {s t : ℝ} {x y : State} (ht : 0 ≤ t) (ha : x 0 = y 0)
    (h : flow s x = flow t y) : s ≤ t := by
  by_contra! hh
  have he := flow_add x ht (sub_pos.mpr hh).le
  rw [add_sub_cancel,h] at he
  have hz := increasing x self_mem_Ici (sub_pos.mpr hh).le (sub_pos.mpr hh)
  dsimp only at hz
  rw [flow_zero,← flow_inj ht he,ha] at hz
  exact hz.false

theorem inj (A : ℝ) : InjOn (fromSlice A) allowed := by
  intro z hz y hy he
  have ht : z 0 = y 0 := le_antisymm
    (time_le hy.1.le (show initial A (drop z) 0 = initial A (drop y) 0 from rfl) he)
    (time_le hz.1.le (show initial A (drop y) 0 = initial A (drop z) 0 from rfl) he.symm)
  change flow (z 0) (initial A (drop z)) = flow (y 0) (initial A (drop y)) at he
  rw [ht] at he
  have hd := init_inj hz.2 hy.2 (flow_inj hy.1.le he)
  ext i
  cases i using Fin.cases with
  | zero => exact ht
  | succ i => exact congrFun hd i

theorem recovery (hy : y ∈ accessible A) :
    accessible A ∈ 𝓝 y ∧ ∃ P : Tangent, HasStrictFDerivAt (recover A) P y ∧
      P.det = 1 ∧ P (field y) = axis := by
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨D,hd,ha,he⟩ := derivative A hz
  obtain ⟨g,P,hg,hp,hi,h0,hf⟩ := inverse hd he
  have hh : ∀ᶠ w in 𝓝 (fromSlice A z), g w ∈ allowed :=
    hg.continuousAt (open_allowed.mem_nhds (h0.symm ▸ hz))
  refine ⟨(hf.and hh).mono fun w hw => ⟨_,hw.2,hw.1⟩,P,
    hg.congr_of_eventuallyEq ?_,hp,ha ▸ hi axis⟩
  filter_upwards [hf,hh] with w hw hm
  exact (inj A hm (Function.invFunOn_mem ⟨_,hm,hw⟩)
    (hw.trans (Function.invFunOn_eq ⟨_,hm,hw⟩).symm))

theorem open_accessible (A : ℝ) : IsOpen (accessible A) :=
  isOpen_iff_mem_nhds.mpr fun _ h => (recovery h).1

end
end Tidal.Areal
