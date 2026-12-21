import Tidal.Regularity.Parametric
import Tidal.Reduced.Radial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prescription
noncomputable section
open scoped NNReal

open Real Quadrature Reduced Landing Turn
open scoped ContDiff ENat
variable {o : Orbit} {κ c θ P A t : ℝ} {g : World} {X : ℕ → World}

def chart (κ c θ : ℝ) (z : Turn.State × ℝ) : Vector :=
  let p := z.1
  let u := θ+exp κ*z.2
  join (Meridian.chart κ (p,u)) (-log (Frame.cone (p 1) u))
    (c + (2*State.h p - p 2*cos u)/exp κ)

theorem smooth (κ c θ : ℝ) : ContDiff ℝ ∞ (chart κ c θ) := by
  have hc (s u : ℝ) : cosh s - cos u*sinh s ≠ 0 := (Frame.cone_pos ..).ne'
  have hh : ContDiff ℝ ∞ State.h := by
    unfold State.h State.n State.φ State.j State.R
    fun_prop (disch := intros; positivity)
  apply contDiff_pi.mpr
  rintro (i|(_|_))
  · exact (contDiff_pi.mp (Meridian.smooth_chart κ) i).comp
      (contDiff_fst.prodMk (by fun_prop))
  · simp only [chart,Reduced.join,Frame.cone]
    fun_prop (disch := intros; apply hc)
  · simp only [chart,Reduced.join]
    fun_prop

theorem identify (h : Radial o κ c θ P g) (ht : o.a ≤ t) (x : ℝ) :
    full g (clock o κ t,x) = chart κ c θ (State.chart o t,x) := by
  rw [Reduced.through (h.through ht),slice,Moor.radial ht,Meridian.express ht]
  simp only [chart,Flux.chart_h ht]
  rfl

end
end Tidal.Prescription
