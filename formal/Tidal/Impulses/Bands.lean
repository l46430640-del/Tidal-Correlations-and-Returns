import Tidal.Impulses.Connection

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulses
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Scattering Transport Periods
open Pilot (Plane jump Deck)
open scoped Classical ENNReal
variable {s : Model} {r : Reference} {P T x y z ε : ℝ} {μ q : Plane}
  {g : FinalGauge r.o r.offset} {S : Set ℝ}
def size (P x y : ℝ) := ENNReal.ofReal (P*(y-x))

theorem band (h : Radial s r) (g : FinalGauge r.o r.offset)
    (hT : s.A ≤ T) (μ : Plane) (x y : ℝ) :
    slab s.P (read s r g μ T ⁻¹' Ioc x y) = size s.P x y := by
  rw [read_law h g hT μ measurableSet_Ioc,Real.volume_Ioc,size,ENNReal.ofReal_mul s.period.le]

theorem bracket (h : Radial s r) (μ : Plane) (x y : ℝ) (he : 0 < ε) :
    size s.P (x+ε) (y-ε) ≤ slab s.P (residual s μ ⁻¹' Ioc x y) ∧
    slab s.P (residual s μ ⁻¹' Ioc x y) ≤ size s.P (x-ε) (y+ε) := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  obtain ⟨T,hT,hε⟩ := ((eventually_ge_atTop s.A).and
    (Metric.tendstoUniformly_iff.mp (accurate h g μ) ε he)).exists
  rw [← band h g hT μ,← band h g hT μ]
  constructor
  · apply measure_mono
    intro q hq
    have hq' := hε q
    rw [Real.dist_eq,abs_lt] at hq'
    obtain ⟨hu,hv⟩ := hq
    exact ⟨by linarith,by linarith⟩
  apply measure_mono
  intro q hq
  have hq' := hε q
  rw [Real.dist_eq,abs_lt] at hq'
  obtain ⟨hu,hv⟩ := hq
  exact ⟨by linarith,by linarith⟩

theorem interval (h : Radial s r) (μ : Plane) (x y : ℝ) :
    slab s.P (residual s μ ⁻¹' Ioc x y) = size s.P x y := by
  have hl : Tendsto (fun ε => size s.P (x+ε) (y-ε)) (𝓝[>] 0) (𝓝 (size s.P x y)) := by
    have hh : Continuous (fun ε => size s.P (x+ε) (y-ε)) := by
      unfold size
      apply ENNReal.continuous_ofReal.comp
      fun_prop
    simpa using (hh.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))).tendsto
  have hu : Tendsto (fun ε => size s.P (x-ε) (y+ε)) (𝓝[>] 0) (𝓝 (size s.P x y)) := by
    have hh : Continuous (fun ε => size s.P (x-ε) (y+ε)) := by
      unfold size
      apply ENNReal.continuous_ofReal.comp
      fun_prop
    simpa using (hh.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))).tendsto
  have he' : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  exact le_antisymm (ge_of_tendsto hu (he'.mono fun _ he =>
    (bracket h μ x y he).2)) (le_of_tendsto hl (he'.mono fun _ he =>
      (bracket h μ x y he).1))

end
end Tidal.Impulses
