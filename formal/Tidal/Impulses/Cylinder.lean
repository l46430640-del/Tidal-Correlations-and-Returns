import Tidal.Impulses.Law

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulses
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Scattering Transport Periods
open Pilot (Plane jump Deck)
open scoped Classical ENNReal
variable {s : Model} {r : Reference} {P T x y z ε : ℝ} {μ q : Plane}
  {g : FinalGauge r.o r.offset} {S : Set ℝ}
def impulse (s : Model) (μ : Plane) (z : Cylinder s.P) :=
  residual s μ (Function.invFun (plane s.P) z)

variable (h : Radial s r)
include h

theorem commute (μ q : Plane) : impulse s μ (plane s.P q) = residual s μ q := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  have hc := cylinder s.P
  obtain ⟨i,hi⟩ := (hc.fibers q _).mp (Function.invFun_eq (hc.onto (plane s.P q))).symm
  rw [impulse,hi]
  exact periodic h μ q i.1

theorem descends (μ : Plane) : Continuous (impulse s μ) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  have hc := cylinder s.P
  apply (hc.openMap.isQuotientMap hc.continuous hc.onto).continuous_iff.mpr
  rw [show impulse s μ ∘ plane s.P = residual s μ from funext (commute h μ)]
  exact continuous h μ

theorem cylinder_law [Fact (0 < s.P)] (μ : Plane) :
    MeasurePreserving (impulse s μ) volume (ENNReal.ofReal s.P • volume) := by
  have hc := (cylinder s.P).measure
  have hh := (descends h μ).measurable
  refine ⟨hh,?_⟩
  rw [← hc.map_eq,Measure.map_map hh hc.measurable,
    show impulse s μ ∘ plane s.P = residual s μ from funext (commute h μ)]
  exact distribution h μ

theorem full : ∀ᵐ z : Space ∂volume, Axial s r z.1.1 z.1.2 := by
  have he : ∀ᵐ p : Liouville.Launch ∂volume, residual s p.1 p.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun h.continuous_residual
      continuous_const).measurableSet).mpr
    refine .of_forall fun μ => ?_
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact null h μ (measurableSet_singleton 0) (measure_singleton _)
  exact (Measure.quasiMeasurePreserving_fst.ae he).mono fun _ hr => h.axial hr

end
end Tidal.Impulses
