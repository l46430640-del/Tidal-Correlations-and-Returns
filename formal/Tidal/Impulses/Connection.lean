import Tidal.Impulses.Cell

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulses
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Scattering Transport Periods
open Pilot (Plane jump Deck)
open scoped Classical ENNReal
variable {s : Model} {r : Reference} {P T x y z ε : ℝ} {μ q : Plane}
  {g : FinalGauge r.o r.offset} {S : Set ℝ}
def shift (s : Model) (r : Reference) (g : FinalGauge r.o r.offset) (μ : Plane) (x : ℝ) :=
  Marked.pairing μ (final s r g x)

theorem continuous_shift (s : Model) (r : Reference) (g : FinalGauge r.o r.offset) (μ : Plane) :
    Continuous (shift s r g μ) := by
  have hb := s.initial.smooth
  unfold shift
  simp only [Marked.pairing,final,Matrix.cons_val,FinalGauge.first,Reference.angle]
  fun_prop

variable (h : Radial s r)
include h

theorem final_periodic (g : FinalGauge r.o r.offset) :
    Function.Periodic (final s r g) s.P := by
  intro x
  have hc (y : ℝ) : Tendsto (fun T => current s T y) atTop (𝓝 (final s r g y)) := by
    simpa only [sub_add_cancel,zero_add] using
      (h.limit g (fun _ => y)).add_const (final s r g y)
  apply tendsto_nhds_unique (hc (x+s.P))
  apply (hc x).congr
  intro T
  obtain ⟨_,h1,h2,_⟩ := Transport.periodic s T x 1
  simp only [one_smul] at h1 h2
  rw [current,current,h1,h2]

def read (s : Model) (r : Reference) (g : FinalGauge r.o r.offset) (μ : Plane)
    (T : ℝ) (q : Plane) := momentum s μ q T-shift s r g μ (FreeFall.track s μ q T)

theorem read_law (g : FinalGauge r.o r.offset) (hT : s.A ≤ T)
    (μ : Plane) (hS : MeasurableSet S) :
    slab s.P ((read s r g μ T) ⁻¹' S) = ENNReal.ofReal s.P * volume S := by
  have hh : Function.Periodic (shift s r g μ) s.P := fun x =>
    congrArg (Marked.pairing μ) (final_periodic h g x)
  exact finite_law s.period ((Pilot.translate_deck hh).comp (evolve_deck hT μ))
    ((Pilot.translation (continuous_shift s r g μ).measurable).comp (h.area hT μ)) hS

theorem accurate (g : FinalGauge r.o r.offset) (μ : Plane) :
    TendstoUniformly (read s r g μ) (residual s μ) atTop := by
  have ht := ((tendsto_exp_neg_atTop_nhds_zero.mul (r.o.h_zero.comp r.time_late)).const_mul
    (gain (μ 0))).div_const s.K
  rw [zero_mul,mul_zero,zero_div] at ht
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop s.A,ht.eventually_lt_const he] with T hT hv q
  rw [dist_comm,Real.dist_eq]
  apply lt_of_le_of_lt _ hv
  rw [le_div_iff₀ s.positive,mul_comm]
  exact h.estimate g hT μ q

end
end Tidal.Impulses
