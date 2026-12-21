import Tidal.AtRest.Torus

open Set Filter Topology Metric MeasureTheory
namespace Tidal.AtRest
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Transport
open Pilot (Plane)
open FreeFall (track tangentAt)
open scoped Classical
variable {s : Model} {r : Reference} {o : Orbit} {T t x y z : ℝ} {q p : Plane}
open Scattering (Space)
open Periods (Phase fullMap)

variable (h : Radial s r)
include h

theorem restore_eq (y : Label) :
    restore s r (label s.P y) = Periods.mark s.P (initial s r y) := by
  apply tendsto_nhds_unique ((last h).tendsto_at (label s.P y))
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  apply (((Periods.full s.P).continuous.tendsto _).comp
    ((uniform_inverse h).tendsto_at y)).congr'
  filter_upwards [eventually_ge_atTop s.A] with T hT
  exact (back h hT (final y)).symm

theorem torus : IsClosedEmbedding (restore s r) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  have hc : Continuous (restore s r) := by
    apply (last h).continuous
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop s.A] with T hT
    obtain ⟨_,_,e,_,he⟩ := Periods.finite h hT
    rw [← he]
    exact e.symm.continuous.comp (by unfold zero;fun_prop)
  apply hc.isClosedEmbedding
  intro u v he
  have ht := (first h).tendsto_at u
  simp only [he] at ht
  have hh := tendsto_nhds_unique ht ((first h).tendsto_at v)
  exact Prod.ext (congrArg (fun z : Phase s.P => z.1.2.1) hh)
    (congrArg (fun z : Phase s.P => z.2) hh)

theorem characterize (w : Phase s.P) :
    w ∈ Set.range (restore s r) ↔ w.1.1 = 0 ∧ Impulses.impulse s w.1.1 w.1.2 = 0 := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := labels s y
    rw [restore_eq h]
    exact ⟨rfl,(Impulses.commute h 0 (curve s r x.1)).trans (specification h x.1).1⟩
  obtain ⟨z,rfl⟩ := (Periods.full s.P).onto w
  rintro ⟨hm,hr⟩
  obtain ⟨x,hx⟩ := (zero_section h).mpr
    (show z.1.1 = 0 ∧ residual s z.1.1 z.1.2 = 0 from
      ⟨hm,(Impulses.commute h z.1.1 z.1.2).symm.trans hr⟩)
  exact ⟨label s.P x,(restore_eq h x).trans (congrArg (Periods.mark s.P) hx)⟩

end
end Tidal.AtRest
