import Tidal.Impulses.Bands

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulses
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Scattering Transport Periods
open Pilot (Plane jump Deck)
open scoped Classical ENNReal
variable {s : Model} {r : Reference} {P T x y z ε : ℝ} {μ q : Plane}
  {g : FinalGauge r.o r.offset} {S : Set ℝ}
variable (h : Radial s r)
include h

theorem continuous (μ : Plane) : Continuous (residual s μ) := by
  have hc := h.continuous_residual.comp
    (show Continuous (fun q : Plane => (μ,q)) from continuous_const.prodMk continuous_id)
  simpa only [Function.comp_def] using! hc

/-- At fixed Killing momenta the residual pushes one period of
Liouville area to P times Lebesgue measure, even without a horizon. -/
theorem distribution (μ : Plane) :
    Measure.map (residual s μ) (slab s.P) = ENNReal.ofReal s.P • (volume : Measure ℝ) := by
  symm
  apply Measure.ext_of_Ioc'
  · intro a b _
    rw [Measure.smul_apply,Real.volume_Ioc,smul_eq_mul,← ENNReal.ofReal_mul s.period.le]
    exact ENNReal.ofReal_ne_top
  intro a b _
  rw [Measure.map_apply (continuous h μ).measurable measurableSet_Ioc,interval h μ,
    Measure.smul_apply,Real.volume_Ioc,smul_eq_mul,← ENNReal.ofReal_mul s.period.le,size]

theorem law (μ : Plane) (hS : MeasurableSet S) :
    slab s.P (residual s μ ⁻¹' S) = ENNReal.ofReal s.P * volume S := by
  rw [← Measure.map_apply (continuous h μ).measurable hS,distribution h,Measure.smul_apply,
    smul_eq_mul]

theorem periodic (μ q : Plane) (k : ℤ) :
    residual s μ (q+jump s.P k) = residual s μ q := by
  apply tendsto_nhds_unique (h.settles _ _).1
  apply (h.settles _ _).1.congr'
  filter_upwards [eventually_ge_atTop s.A] with T ht
  have he : FreeFall.phase s μ (q+jump s.P k) T = FreeFall.phase s μ q T+jump s.P k :=
    motion ht μ q k
  simp [kinetic,he]

theorem null (μ : Plane) (hS : MeasurableSet S) (hn : volume S = 0) :
    volume (residual s μ ⁻¹' S) = 0 := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  have hc := cylinder s.P
  have hh : volume (residual s μ ⁻¹' S ∩ base s.P) = 0 := by
    rw [← Measure.restrict_apply ((continuous h μ).measurable hS)]
    exact (law h μ hS).trans (by rw [hn,mul_zero])
  apply measure_mono_null (t := ⋃ i : ℤ, (fun q => q-jump s.P i) ⁻¹'
    (residual s μ ⁻¹' S ∩ base s.P))
  · intro q hq
    obtain ⟨i,hi,_⟩ := hc.tile q
    refine mem_iUnion.mpr ⟨i.1,?_,hi⟩
    change residual s μ (q-jump s.P i.1) ∈ S
    have hu := periodic h μ (q-jump s.P i.1) i.1
    rw [sub_add_cancel] at hu
    rwa [← hu]
  apply measure_iUnion_null
  intro i
  simpa only [sub_eq_add_neg,measure_preimage_add_right] using hh

theorem generic (μ : Plane) : ∀ᵐ q ∂volume, Axial s r μ q := by
  have hh := null h μ (measurableSet_singleton 0) (measure_singleton _)
  have ha : ∀ᵐ q ∂volume, residual s μ q ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact hh
  exact ha.mono fun _ he => h.axial he

end
end Tidal.Impulses
