import Tidal.Returns.Data

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State Geometry Quadrature
variable {x : State} {A κ K c θ P : ℝ} {b : Marked.Base} {s r : Model} {o : Orbit}

open Tidal.Frame Replica
variable {t T : ℝ}

/-- Read the radius, momentum and two logarithms at the pole of angle zero. -/
def northLabel (κ θ : ℝ) := -θ/exp κ

def extract (T κ θ : ℝ) (d : Collar.Piece) : State :=
  let z := northLabel κ θ
  ![T-κ,d.p .f z,d.p .n z*d.p .w z,log (d.p .n z),2*(d.d z+log (d.p .n z))]

def constant (T κ θ : ℝ) (d : Collar.Piece) : ℝ :=
  let x := extract T κ θ d
  d.q (northLabel κ θ)-(2*h x-x 2)/exp κ

theorem north (κ θ : ℝ) : θ + exp κ*northLabel κ θ = 0 := by
  rw [northLabel,mul_div_cancel₀ _ (exp_pos κ).ne',add_neg_cancel]

theorem extract_record (hn : x 0+κ = T) :
    extract T κ θ (record x κ c θ) = x := by
  have hc : cone (x 1) 0 = exp (-x 1) := by
    rw [cone,cos_zero,one_mul,cosh_eq,sinh_eq]
    ring
  have ht : tilt (x 1) 0 = -1 := by simpa using (Latitude.tilt_axis sin_zero (x 1)).1
  subst T
  ext i
  fin_cases i <;> simp [extract,record,Takeoff.circle,north,hc,ht,n,log_exp] <;>
    field_simp

theorem constant_record (hn : x 0+κ = T) :
    constant T κ θ (record x κ c θ) = c := by
  rw [constant,extract_record hn]
  simp [record,north]

def state (s : Model) (κ θ T : ℝ) := extract T κ θ (s.g.record T)

theorem Given.start (h : Given x κ c θ K b s) : state s κ θ s.A = x := by
  rw [state,h.values,extract_record h.time.symm]

theorem along (h : Reduced.Radial o κ c θ s.P s.g) (ht : o.a ≤ t) :
    state s κ θ (Landing.clock o κ t) = chart o t := by
  rw [state,h.slices _ ht,← chart_record ht]
  exact extract_record rfl

end
end Tidal.Returns
