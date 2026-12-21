import Tidal.Transits.Strip
import Tidal.Sensor.Angle
import Tidal.Plateau.Spread

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Sharp Spectral
variable {s : Scale ℕ} {T Θ : ℕ → ℝ} {X : Core s.K} {h z' : s.K}
  {l w m : ℕ → ℂ} {ρ : ℕ → ℝ}

theorem divide (hw : 0 ≤ x) (hl : 0 ≤ y) (hq : 0 < z) :
    |(x/y-z)*(z*y^2)| ≤ |x^2-z^2*y^2| := by
  rcases hl.eq_or_lt with he|he
  · subst y; simpa using sq_nonneg x
  rw [show (x/y-z)*(z*y^2) = (x-z*y)*(z*y) by field_simp,
    show x^2-z^2*y^2 = (x-z*y)*(x+z*y) by ring,abs_mul,abs_mul (x-z*y) (x+z*y),
    abs_of_nonneg (mul_nonneg hq.le hl),abs_of_nonneg (by positivity : 0 ≤ x+z*y)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw) (abs_nonneg _)

/-- Take the quotient of the two extreme radii without differentiating
the sorting operation or choosing a square-root branch. -/
theorem wing (e : Latitude.Start s a C)
    (p : View s (fun _ => a) id X T Θ h z')
    (M : Modes s (fun _ => a) id X T Θ h z' ρ m l w) :
    Fast s ρ (fun i => ‖w i‖/‖l i‖-(origin a i).q) := by
  have hp : 0 < ns (side X.H X.P h z' X.β) := ns_pos.mpr (mul_ne_zero (base_ne p.sweep)
    (p.sweep.circle (p.sweep.radius_eq p.unit)).base)
  have hn : Read s (fun i => ‖l i‖^2) (ns (side X.H X.P h z' X.β)) := by
    simpa only [Complex.normSq_eq_norm_sq] using M.low.left.normSq
  have hq := zero_lt_one.trans p.sweep.ordered
  refine Fast.cancel ?_ (p.read_q.mul hn) (mul_pos hq hp).ne'
  apply Letter.Tilt.squeeze (M.high.norms.sub (M.low.norms.mul (p.read_q.pow 2)))
  filter_upwards [p.location,e.control,p.read_q.positive hq] with i hi hc hq'
  have hv : (origin a i).Valid := Finite.valid hc i
  simp only [id,Sharp.start,atPoint] at hq' ⊢
  rw [wing_ratio hv (pose_valid (active hi) _)]
  convert divide (norm_nonneg (w i)) (norm_nonneg (l i)) hq' using 2
  ring

end
end Tidal.Transits
