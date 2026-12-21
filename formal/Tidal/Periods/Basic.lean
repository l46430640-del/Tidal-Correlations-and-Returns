import Tidal.Periods.Product

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Periods
noncomputable section
open scoped NNReal

open scoped Classical ContDiff ENNReal
variable {E X I : Type} [AddCommGroup E] [TopologicalSpace E]
  [MeasureSpace E]
  [TopologicalSpace X] [MeasureSpace X] [InvolutiveNeg I]
  {π₀ : E → X} {D : Set E} {δ : I → E} {F : E → E}

open Pilot (Plane)
variable {P : ℝ}

theorem plain (E : Type) [AddCommGroup E] [TopologicalSpace E] [MeasureSpace E] :
    Cell (id : E → E) univ (fun _ : Fin 1 => (0:E)) := by
  refine ⟨fun S h => by simpa using h,continuous_id,Function.surjective_id,fun x y => ?_,by simp,
    fun x => ⟨0,mem_univ _,fun j _ => Subsingleton.elim j 0⟩,MeasurableSet.univ,?_⟩
  · simp [eq_comm]
  rw [Measure.restrict_univ]
  exact MeasurePreserving.id _

theorem circle (P : ℝ) [hP : Fact (0 < P)] :
    Cell (fun x : ℝ => (x : AddCircle P)) (Ioc 0 P) (fun i : ℤ => i • P) := by
  have hh := AddCircle.isCoveringMap_coe P
  refine ⟨hh.isLocalHomeomorph.isOpenMap,hh.continuous,QuotientAddGroup.mk_surjective,
    ?_,fun i => neg_smul _ _,?_,measurableSet_Ioc,?_⟩
  · intro x y
    rw [eq_comm,← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
    exact exists_congr fun i => by rw [eq_comm,sub_eq_iff_eq_add']
  · intro x
    simpa only [zero_add] using existsUnique_sub_zsmul_mem_Ioc hP.out x 0
  simpa only [zero_add] using AddCircle.measurePreserving_mk P 0

def pair : Plane ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ

theorem pair_measure {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) :
    MeasurePreserving pair (volume.restrict (pair ⁻¹' S)) (volume.restrict S) := by
  have he : MeasurePreserving pair volume volume := volume_preserving_finTwoArrow ℝ
  refine ⟨he.measurable,Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply he.measurable hA,Measure.restrict_apply (he.measurable hA),
    ← preimage_inter,he.measure_preimage (hA.inter hs).nullMeasurableSet,Measure.restrict_apply hA]

theorem Cell.pairing {p : ℝ × ℝ → X} {S : Set (ℝ × ℝ)} {d : I → ℝ × ℝ}
    (h : Cell p S d) : Cell (p ∘ pair) (pair ⁻¹' S) (pair.symm ∘ d) := by
  refine ⟨h.openMap.comp pair.isOpenMap,h.continuous.comp pair.continuous,
    h.onto.comp pair.surjective,?_,?_,?_,pair.continuous.measurable h.measurable,
    h.measure.comp (pair_measure h.measurable)⟩
  · intro x y
    rw [Function.comp_apply,Function.comp_apply,h.fibers]
    exact exists_congr fun i => by
      rw [← pair.injective.eq_iff (a := y),map_add,Function.comp_apply,
        ContinuousLinearEquiv.apply_symm_apply]
  · simp [h.negative]
  intro x
  simpa only [mem_preimage,map_sub,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
    using! h.tile (pair x)

end
end Tidal.Periods
