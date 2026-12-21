import Tidal.Returns.AxisLaw
import Tidal.Kinetic.Minimum

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State Geometry Quadrature
variable {x : State} {A κ K c θ P : ℝ} {b : Marked.Base} {s r : Model} {o : Orbit}

open Replica
open Landing (clock)
variable {t u B β q : ℝ} {f : ℝ → State}

def kinetic (f : ℝ → State) (A B : ℝ) := ∫ v in A..B, (f v 2)^2
def total (f : ℝ → State) (A B : ℝ) := ∫ v in A..B, energy (f v)

theorem chart_energy (ht : o.a ≤ t) : energy (chart o t) = o.e t := by
  rw [energy,j,show R (chart o t) = o.R t from o.area_eq ht]
  rfl

theorem integral (hg : Reduced.Radial o κ c θ s.P s.g) (hs : Continuous (state s κ θ))
    (ht : o.a ≤ t) (hu : t ≤ u) (β : ℝ) :
    let f := state s κ θ
    let A := clock o κ t
    let B := clock o κ u
    kinetic f A B-β*total f A B = Kinetic.work o β t u := by
  let τ := clock o κ
  have hτ : ContinuousOn τ (uIcc t u) := by
    rw [uIcc_of_le hu]
    exact fun _ hv => ((o.dT (ht.trans hv.1)).add_const κ).continuousAt.continuousWithinAt
  have hd (v) (hv : v ∈ Ioo (min t u) (max t u)) : HasDerivAt τ (o.n v) v := by
    rw [min_eq_left hu,max_eq_right hu] at hv
    exact (o.dT (ht.trans hv.1.le)).add_const κ
  have hn (v) (hv : v ∈ Ioo (min t u) (max t u)) : 0 ≤ o.n v := by
    rw [min_eq_left hu,max_eq_right hu] at hv
    exact (o.npos (ht.trans hv.1.le)).le
  have hp : Continuous (fun v => (state s κ θ v 2)^2) := by fun_prop
  have he : Continuous (fun v => β*energy (state s κ θ v)) := by
    unfold energy j R
    fun_prop
  dsimp only [kinetic,total]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    (hp.intervalIntegrable ..) (he.intervalIntegrable ..)]
  rw [← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hτ hd hn]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hu] at hv
  have ha := ht.trans hv.1
  simp only [Function.comp_apply,τ,along hg ha,chart_energy ha,Kinetic.density]
  exact mul_comm ..

end
end Tidal.Returns
