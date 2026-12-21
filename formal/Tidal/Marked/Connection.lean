import Tidal.Regularity.Extension
import Tidal.Reduced.Traveller

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Marked
noncomputable section
open scoped NNReal

open Real Quadrature Reduced Regularity
open scoped ContDiff ENat
abbrev Base := Fin 2 → ℝ → ℝ
abbrev Slot := Index ⊕ Fin 2
abbrev View := Values Slot
abbrev Field := Weaver.Point → (Slot → ℝ)
variable {P A K x t : ℝ} {b : Base} {g : World} {p : Weaver.Point}

def current (K : ℝ) (z : Stability.Basis Index) : Pilot.Plane :=
  let a := exp (-z.1-six z.2 0)*exp (2*((six z.2 1 + log 2)/2))/K
  ![-shear z.2*a,a]

theorem smooth_current (K : ℝ) : ContDiff ℝ ∞ (current K) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [current,six,shear] <;> fun_prop

def fields (A K : ℝ) (b : Base) (g : World) : Marked.Field :=
  addFields A b (current K) (full g)

def gauge (A K : ℝ) (b : Base) (g : World) (p : Weaver.Point) (i : Fin 2) :=
  fields A K b g p (.inr i)

theorem evolves (hg : Solution P g) (hb : Start P b) (A K : ℝ) :
    Stability.Sol (attach system (smooth_current K)) P (fields A K b g) :=
  combined (sol hg) (smooth_current K) hb A

theorem data (A K : ℝ) (b : Base) (g : World) (x : ℝ) (i : Fin 2) :
    gauge A K b g (A,x) i = b i x :=
  congrFun (initialField (full g) (current K) b A i) x

theorem derivative (hg : Solution P g) (A K : ℝ) (b : Base) (t x : ℝ) :
    HasDerivAt (fun s => gauge A K b g (s,x))
      ![-g.q (t,x) * (g.density (t,x)*exp (2*g.twist (t,x))/K),
         g.density (t,x)*exp (2*g.twist (t,x))/K] t := by
  rw [hasDerivAt_pi]
  intro i
  exact slope A (b i) (rates (sol hg) (smooth_current K) i).smooth.continuous t x

def pairing (μ a : Pilot.Plane) := μ 0*a 0+μ 1*a 1

theorem shift_rate (hg : Solution P g) (A K : ℝ) (b : Base) (μ : Pilot.Plane) (t x : ℝ) :
    HasDerivAt (fun s => pairing μ (gauge A K b g (s,x)))
      (Pilot.metric g (charge K μ) |>.push (t,x)) t := by
  have hh := hasDerivAt_pi.mp (derivative hg A K b t x)
  apply (((hh 0).const_mul (μ 0)).add ((hh 1).const_mul (μ 1))).congr_deriv
  simp [Pilot.metric,Pilot.shifted,charge]
  ring

theorem measurable (hb : Start P b) (μ : Pilot.Plane) :
    Measurable (fun x => pairing μ (fun i => b i x)) :=
  ((continuous_const.mul (hb.smooth 0).continuous).add
    (continuous_const.mul (hb.smooth 1).continuous)).measurable

end
end Tidal.Marked
