import Tidal.Transport.Deck
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Periods
noncomputable section
open scoped NNReal

open scoped Classical ContDiff ENNReal
variable {E X I : Type} [AddCommGroup E] [TopologicalSpace E]
  [MeasureSpace E]
  [TopologicalSpace X] [MeasureSpace X] [InvolutiveNeg I]
  {π₀ : E → X} {D : Set E} {δ : I → E} {F : E → E}

/-- A set of representatives with its unnormalized quotient volume.
The fibers of the chart are translates of the same countable lattice. -/
structure Cell (π₀ : E → X) (D : Set E) (δ : I → E) : Prop where
  openMap : IsOpenMap π₀
  continuous : Continuous π₀
  onto : Function.Surjective π₀
  fibers : ∀ x y, π₀ x = π₀ y ↔ ∃ i, y = x+δ i
  negative : ∀ i, δ (-i) = -δ i
  tile : ∀ x, ∃! i, x-δ i ∈ D
  measurable : MeasurableSet D
  measure : MeasurePreserving π₀ (volume.restrict D) volume

def Respects (δ : I → E) (F : E → E) := ∀ x i, F (x+δ i) = F x+δ i

def project (π₀ : E → X) (F : E → E) : X → X :=
  π₀ ∘ F ∘ Function.invFun π₀

namespace Cell
variable (h : Cell π₀ D δ) (he : Respects δ F)
include h

theorem shifted (x : E) (i : I) : π₀ (x+δ i) = π₀ x :=
  ((h.fibers x _).mpr ⟨i,rfl⟩).symm

theorem minus (x : E) (i : I) : π₀ (x-δ i) = π₀ x := by
  rw [sub_eq_add_neg,← h.negative,h.shifted]

theorem tiling (x : E) : ∃! i, x+δ i ∈ D := by
  obtain ⟨i,hi,hu⟩ := h.tile x
  refine ⟨-i,by dsimp only; rwa [h.negative,← sub_eq_add_neg],fun j hj => ?_⟩
  have hv : -j = i := hu _ (by dsimp only; rwa [h.negative,sub_neg_eq_add])
  rw [← hv,neg_neg]

include he

theorem commutes (x : E) : project π₀ F (π₀ x) = π₀ (F x) := by
  obtain ⟨i,hi⟩ := (h.fibers x _).mp (Function.invFun_eq (h.onto (π₀ x))).symm
  rw [project,Function.comp_apply,Function.comp_apply,hi,he,h.shifted]

theorem descends (hc : Continuous F) : Continuous (project π₀ F) := by
  apply (h.openMap.isQuotientMap h.continuous h.onto).continuous_iff.mpr
  rw [show project π₀ F ∘ π₀ = π₀ ∘ F from funext (h.commutes he)]
  exact h.continuous.comp hc

theorem surjective (hf : Function.Surjective F) : Function.Surjective (project π₀ F) := by
  intro y
  obtain ⟨x,rfl⟩ := h.onto y
  obtain ⟨z,rfl⟩ := hf x
  exact ⟨π₀ z,h.commutes he z⟩

theorem injective (hf : Function.Injective F) : Function.Injective (project π₀ F) := by
  intro x y hxy
  obtain ⟨p,rfl⟩ := h.onto x
  obtain ⟨q,rfl⟩ := h.onto y
  rw [h.commutes he,h.commutes he] at hxy
  obtain ⟨i,hi⟩ := (h.fibers ..).mp hxy
  rw [← he] at hi
  rw [hf hi,h.shifted]

theorem homeomorphism {e : E ≃ₜ E} (hf : (e : E → E) = F) :
    ∃ f : X ≃ₜ X, (f : X → X) = project π₀ F ∧ (f.symm : X → X) = project π₀ e.symm := by
  subst F
  have hi : Respects δ e.symm := by
    intro x i
    apply e.injective
    rw [he,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  have hl : Function.LeftInverse (project π₀ e.symm) (project π₀ e) := by
    intro x
    obtain ⟨p,rfl⟩ := h.onto x
    rw [h.commutes he,h.commutes hi,Homeomorph.symm_apply_apply]
  have hr : Function.RightInverse (project π₀ e.symm) (project π₀ e) := by
    intro x
    obtain ⟨p,rfl⟩ := h.onto x
    rw [h.commutes hi,h.commutes he,Homeomorph.apply_symm_apply]
  exact ⟨⟨⟨_,_,hl,hr⟩,h.descends he e.continuous,h.descends hi e.symm.continuous⟩,rfl,rfl⟩

end Cell

end
end Tidal.Periods
