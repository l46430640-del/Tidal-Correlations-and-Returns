import Tidal.Periods.Cell

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Periods
noncomputable section
open scoped NNReal

open scoped Classical ContDiff ENNReal
variable {E X I : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)]
  [TopologicalSpace X] [MeasureSpace X] [BorelSpace X] [Countable I] [InvolutiveNeg I]
  {π₀ : E → X} {D : Set E} {δ : I → E} {F : E → E}

theorem divide {Y : Type} [MeasureSpace Y] {J : Type} [Countable J]
    {A : J → Set Y} (ha : ∀ i, MeasurableSet (A i)) (ht : ∀ x, ∃! i, x ∈ A i)
    {S : Set Y} (hs : MeasurableSet S) :
    volume S = ∑' i, volume (S ∩ A i) := by
  have hd : Pairwise (Function.onFun Disjoint (fun i => S ∩ A i)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy => hij ((ht x).unique hx.2 hy.2)
  rw [← measure_iUnion hd (fun i => hs.inter (ha i))]
  exact congrArg _ (Set.ext fun x => ⟨fun hx => by
    obtain ⟨i,hi,_⟩ := ht x
    exact mem_iUnion.mpr ⟨i,hx,hi⟩,fun hx => by
    obtain ⟨_,ht',_⟩ := mem_iUnion.mp hx
    exact ht'⟩)

namespace Cell
variable (h : Cell π₀ D δ) (he : Respects δ F)
include h he

omit [BorelSpace X] in
/-- Cut the incoming cell according to the outgoing cell and translate
each piece back. No injectivity of the map is required. -/
theorem compare (hf : Measurable F) {S : Set X} (hs : MeasurableSet S) :
    volume ((π₀ ∘ F) ⁻¹' S ∩ D) = volume (F ⁻¹' (π₀ ⁻¹' S ∩ D)) := by
  let A := fun i => {x | F x+δ i ∈ D}
  let B := fun i => {x | x-δ i ∈ D}
  have ha (i) : MeasurableSet (A i) := (hf.add_const (δ i)) h.measurable
  have hb (i) : MeasurableSet (B i) := (measurable_id.sub_const (δ i)) h.measurable
  have hp := h.measure.measurable hs
  rw [preimage_comp,divide ha (fun x => h.tiling (F x)) ((hf hp).inter h.measurable),
    divide hb h.tile (hf (hp.inter h.measurable))]
  apply tsum_congr
  intro i
  rw [← measure_preimage_add_right (δ i) (μ := (volume : Measure E))
    (F ⁻¹' (π₀ ⁻¹' S ∩ D) ∩ B i)]
  apply congrArg (fun V : Set E => volume V)
  ext x
  change (π₀ (F x) ∈ S ∧ x ∈ D) ∧ F x+δ i ∈ D ↔
    (π₀ (F (x+δ i)) ∈ S ∧ F (x+δ i) ∈ D) ∧ x+δ i-δ i ∈ D
  rw [he,h.shifted,add_sub_cancel_right]
  tauto

theorem preserves (hc : Continuous F) (hp : MeasurePreserving F volume volume) :
    MeasurePreserving (project π₀ F) volume volume := by
  have hm := (h.descends he hc).measurable
  refine ⟨hm,Measure.ext fun S hs => ?_⟩
  rw [Measure.map_apply hm hs,← h.measure.measure_preimage (hm hs).nullMeasurableSet,
    ← h.measure.measure_preimage hs.nullMeasurableSet,
    Measure.restrict_apply (h.measure.measurable (hm hs)),Measure.restrict_apply (h.measure.measurable hs),
    ← preimage_comp,show project π₀ F ∘ π₀ = π₀ ∘ F from funext (h.commutes he),
    h.compare he hp.measurable hs,hp.measure_preimage ((h.measure.measurable hs).inter
      h.measurable).nullMeasurableSet]

end Cell

end
end Tidal.Periods
