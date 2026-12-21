import Tidal.Periods.Measure
import Tidal.Photon.Scale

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

abbrev Parameter := unitInterval × ℝ

/-- A pair of inverse maps on the admissible covectors. The maps
are extended by the identity on the excluded zero section. -/
structure Family {E : Type} [TopologicalSpace E] [MeasureSpace E]
    (Ω : ℝ → Set E) (F G : Parameter → E → E) : Prop where
  opens : ∀ a, IsOpen (Ω a)
  domain : ∀ p x, F p x ∈ Ω p.2 ↔ x ∈ Ω p.2
  fixes : ∀ p x, x ∉ Ω p.2 → F p x = x
  undo : ∀ p, Function.LeftInverse (G p) (F p)
  redo : ∀ p, Function.RightInverse (G p) (F p)
  joint : ∀ p x, x ∈ Ω p.2 → ContinuousAt (Function.uncurry F) (p,x)
  back : ∀ p x, x ∈ Ω p.2 → ContinuousAt (Function.uncurry G) (p,x)
  measure : ∀ p, MeasurePreserving (F p) volume volume

variable {E : Type} [TopologicalSpace E] [MeasureSpace E] {Ω : ℝ → Set E}
  {F G : Parameter → E → E} {p : Parameter} {x : E}

namespace Family

variable (h : Family Ω F G)

include h in
theorem range (p : Parameter) (x : E) : G p x ∈ Ω p.2 ↔ x ∈ Ω p.2 := by
  rw [← h.domain p (G p x),h.redo p x]

def homeo (p : Parameter) : Ω p.2 ≃ₜ Ω p.2 where
  toFun z := ⟨F p z,(h.domain p z).mpr z.2⟩
  invFun z := ⟨G p z,(h.range p z).mpr z.2⟩
  left_inv z := Subtype.ext (h.undo p z)
  right_inv z := Subtype.ext (h.redo p z)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (h.joint p z z.2).comp (x := z) (f := fun y : Ω p.2 => (p,y.val)) (by fun_prop)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (h.back p z z.2).comp (x := z) (f := fun y : Ω p.2 => (p,y.val)) (by fun_prop)

include h in
theorem homeomorphism (p : Parameter) :
    ∃ e : Ω p.2 ≃ₜ Ω p.2, (∀ z, (e z).val = F p z) ∧ ∀ z, (e.symm z).val = G p z :=
  ⟨h.homeo p,fun _ => rfl,fun _ => rfl⟩

include h in
theorem preserves [BorelSpace E] (p : Parameter) :
    MeasurePreserving (F p) (volume.restrict (Ω p.2)) (volume.restrict (Ω p.2)) := by
  have he := h.measure p
  have hk : F p ⁻¹' Ω p.2 = Ω p.2 := ext fun _ => h.domain p _
  refine ⟨he.measurable,Measure.ext fun S hs => ?_⟩
  rw [Measure.map_apply he.measurable hs,Measure.restrict_apply (he.measurable hs),
    Measure.restrict_apply hs,← hk,← preimage_inter,
    he.measure_preimage (hs.inter (h.opens _).measurableSet).nullMeasurableSet,hk]

end Family

end
end Tidal.CausalMap
