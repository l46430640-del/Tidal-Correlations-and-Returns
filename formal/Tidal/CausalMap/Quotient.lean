import Tidal.CausalMap.Project

open Set Filter Topology Metric MeasureTheory
namespace Tidal.CausalMap
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica
open Pilot (Plane jump Deck)
open Liouville Transport
open Scattering (Space FinalGauge exists_gauge)
open Volterra (Exact Through Trajectory)
open Optical (Travel)
open Photon (alive)
open scoped Classical ContDiff
variable {s : Model} {r : Reference} {a b l t T : ℝ} {u : unitInterval}
  {g : FinalGauge r.o r.offset} {μ q : Plane} {z w : Space}

open Periods
variable {E X I : Type} [AddCommGroup E] [TopologicalSpace E] [MeasureSpace E]
  [TopologicalSpace X] [MeasureSpace X] [InvolutiveNeg I]
  {π₀ : E → X} {D : Set E} {δ : I → E} {Ω : ℝ → Set E} {Ψ : ℝ → Set X}
  {F G : Parameter → E → E} {p : Parameter} {x : E}

variable [BorelSpace E] [IsTopologicalAddGroup E] [Measure.IsAddRightInvariant (volume : Measure E)]
  [BorelSpace X] [Countable I]

theorem quotient (h : Cell π₀ D δ)
    (hf : Family Ω F G) (he : ∀ p, Respects δ (F p)) (hg : ∀ p, Respects δ (G p))
    (hΨ : ∀ a, IsOpen (Ψ a)) (hd : ∀ a x, π₀ x ∈ Ψ a ↔ x ∈ Ω a) :
    Family Ψ (descendMap π₀ F) (descendMap π₀ G) := by
  refine ⟨hΨ,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p y
    obtain ⟨x,rfl⟩ := h.onto y
    rw [descendMap,h.commutes (he p),hd,hd,hf.domain]
  · intro p y hy
    obtain ⟨x,rfl⟩ := h.onto y
    rw [descendMap,h.commutes (he p),hf.fixes p x (mt (hd _ _).mpr hy)]
  · intro p y
    obtain ⟨x,rfl⟩ := h.onto y
    rw [descendMap,descendMap,h.commutes (he p),h.commutes (hg p),hf.undo p x]
  · intro p y
    obtain ⟨x,rfl⟩ := h.onto y
    rw [descendMap,descendMap,h.commutes (hg p),h.commutes (he p),hf.redo p x]
  · intro p y hy
    obtain ⟨x,rfl⟩ := h.onto y
    exact project_joint h he (hf.joint p x ((hd _ _).mp hy))
  · intro p y hy
    obtain ⟨x,rfl⟩ := h.onto y
    exact project_joint h hg (hf.back p x ((hd _ _).mp hy))
  intro p
  have hm := projected_measurable h hf he hΨ hd p
  have hp := hf.measure p
  refine ⟨hm,Measure.ext fun S hs => ?_⟩
  rw [Measure.map_apply hm hs,← h.measure.measure_preimage (hm hs).nullMeasurableSet,
    ← h.measure.measure_preimage hs.nullMeasurableSet,
    Measure.restrict_apply (h.measure.measurable (hm hs)),Measure.restrict_apply (h.measure.measurable hs),
    ← preimage_comp,show descendMap π₀ F p ∘ π₀ = π₀ ∘ F p from funext (h.commutes (he p)),
    h.compare (he p) hp.measurable hs,hp.measure_preimage ((h.measure.measurable hs).inter
      h.measurable).nullMeasurableSet]

end
end Tidal.CausalMap
