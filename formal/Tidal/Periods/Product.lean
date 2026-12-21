import Tidal.Periods.Cell

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Periods
noncomputable section
open scoped NNReal

open scoped Classical ContDiff ENNReal
variable {E X I : Type} [AddCommGroup E] [TopologicalSpace E]
  [MeasureSpace E]
  [TopologicalSpace X] [MeasureSpace X] [InvolutiveNeg I]
  {π₀ : E → X} {D : Set E} {δ : I → E} {F : E → E}

variable {A B J : Type} [AddCommGroup A] [TopologicalSpace A] [MeasureSpace A]
  [TopologicalSpace B] [MeasureSpace B] [InvolutiveNeg J]
  {π₁ : A → B} {D₁ : Set A} {δ₁ : J → A}
  [SFinite (volume : Measure E)] [SFinite (volume : Measure A)]

theorem Cell.prod (h : Cell π₀ D δ) (k : Cell π₁ D₁ δ₁) :
    Cell (Prod.map π₀ π₁) (D ×ˢ D₁) (Prod.map δ δ₁) := by
  refine ⟨h.openMap.prodMap k.openMap,h.continuous.prodMap k.continuous,
    h.onto.prodMap k.onto,?_,?_,?_,h.measurable.prod k.measurable,?_⟩
  · rintro ⟨x,u⟩ ⟨y,v⟩
    simp only [Prod.map_apply,Prod.mk.injEq,h.fibers,k.fibers]
    constructor
    · rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
      exact ⟨(i,j),rfl⟩
    rintro ⟨⟨i,j⟩,he⟩
    exact ⟨⟨i,congrArg Prod.fst he⟩,⟨j,congrArg Prod.snd he⟩⟩
  · exact fun i => Prod.ext (h.negative i.1) (k.negative i.2)
  · rintro ⟨x,u⟩
    obtain ⟨i,hi,h₁⟩ := h.tile x
    obtain ⟨j,hj,h₂⟩ := k.tile u
    exact ⟨(i,j),⟨hi,hj⟩,fun a ha => Prod.ext (h₁ a.1 ha.1) (h₂ a.2 ha.2)⟩
  have he := h.measure.prod k.measure
  rw [Measure.prod_restrict] at he
  exact he

end
end Tidal.Periods
