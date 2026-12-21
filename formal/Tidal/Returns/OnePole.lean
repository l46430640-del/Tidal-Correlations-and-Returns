import Tidal.Returns.AxisLaw

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State Geometry Quadrature
variable {x : State} {A κ K c θ P : ℝ} {b : Marked.Base} {s r : Model} {o : Orbit}

variable {y : State} {d T : ℝ}

/-- Five field values at a single point of a Cauchy slice. -/
def pointData (v : Collar.Piece) (z : ℝ) : Fin 5 → ℝ :=
  ![v.p .f z,v.p .w z,v.p .n z,v.d z,v.q z]

theorem same_data {v u : Collar.Piece}
    (he : pointData v (northLabel κ θ) = pointData u (northLabel κ θ)) (T : ℝ) :
    extract T κ θ v = extract T κ θ u ∧ constant T κ θ v = constant T κ θ u := by
  let z := northLabel κ θ
  have hf : v.p .f z = u.p .f z := congrFun he 0
  have hw : v.p .w z = u.p .w z := congrFun he 1
  have hn : v.p .n z = u.p .n z := congrFun he 2
  have hd : v.d z = u.d z := congrFun he 3
  have hq : v.q z = u.q z := congrFun he 4
  have hx : extract T κ θ v = extract T κ θ u := by
    simp only [extract,show northLabel κ θ = z from rfl,hf,hw,hn,hd]
  exact ⟨hx,by rw [constant,constant,hx,hq]⟩

/-- Among radial metrics with fixed marking, frequency and phase,
the data at the pole at any area determine the entire solution. -/
theorem one_pole (hs : Given x κ c θ K b s) (hr : Given y κ d θ K b r)
    (hx : Flux.Active x) (hy : Flux.Active y) (ha : s.A = r.A)
    (he : pointData (s.g.record T) (northLabel κ θ) =
      pointData (r.g.record T) (northLabel κ θ)) : s = r := by
  obtain ⟨hsd,hsx,hsc⟩ := hs.axis hx
  obtain ⟨hrd,hry,hrc⟩ := hr.axis hy
  obtain ⟨hv,hw⟩ := same_data he T
  have hc := (hsc T).2.2.symm.trans (hw.trans (hrc T).2.2)
  have hl := hsd.unique hrd hv
  rw [hl,ha,hry] at hsx
  subst y d
  exact hs.unique hr

end
end Tidal.Returns
