import Tidal.Periods.Basic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Periods
noncomputable section
open scoped NNReal

open scoped Classical ContDiff ENNReal
open Pilot (Plane jump Deck)
open Scattering (Space)
open Transport
variable {P : ℝ} {s : Geometry.Model} {r : Replica.Reference} {T l t : ℝ} {μ q : Plane}

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- A continuous lift missing one value of the circle stays between
two adjacent lifts of that value. -/
theorem fence {f : ℝ → ℝ} [Fact (0 < P)] {x : AddCircle P}
    (hc : ContinuousOn f (Ici T)) (he : ∀ t ≥ T, (f t : AddCircle P) ≠ x) :
    ∃ A, ∀ t ≥ T, f t ∈ Icc A (A+P) := by
  obtain ⟨y,rfl⟩ := (circle P).onto x
  obtain ⟨j,hj,_⟩ := (circle P).tile (f T-y)
  change f T-y-j • P ∈ Ioc 0 P at hj
  let A := y+j • P
  have hl : (A : AddCircle P) = y := (circle P).shifted y j
  have hh : ((A+P : ℝ) : AddCircle P) = y := (AddCircle.coe_add_period P A).trans hl
  refine ⟨A,fun t ht => ?_⟩
  have hf : ContinuousOn f (Icc T t) := hc.mono Icc_subset_Ici_self
  constructor
  · by_contra! h
    obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' ht hf
      (show A ∈ Icc (f t) (f T) from ⟨h.le,by unfold A; linarith only [hj.1]⟩)
    exact he _ hu.1 (eq.symm ▸ hl)
  by_contra! h
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc ht hf
    (show A+P ∈ Icc (f T) (f t) from ⟨by unfold A; linarith only [hj.2],h.le⟩)
  exact he _ hu.1 (eq.symm ▸ hh)

end
end Tidal.Periods
