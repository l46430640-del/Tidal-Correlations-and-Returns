import Tidal.Circuit.Lift
import Tidal.Rigidity.Center

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Circuit
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Tides Rigidity
variable {o : Orbit} {t θ x y c d b : ℝ} {z : ℂ}

/-- A continuous choice of phase loses two full revolutions
per positive circuit. The magnitude is strictly positive. -/
structure Cycle (f : ℝ → ℂ) (P : ℝ) (d : ℝ → ℝ) : Prop where
  continuous : Continuous d
  step : ∀ x, d (x+P) = d x-4*π
  value : ∀ x, ∃ b : ℝ, 0 < b ∧ f x = (b:ℂ)*turn (d x)

theorem magnitude (ht : o.a ≤ t) (θ : ℝ) :
    scalar o (t,θ) = (coeff o (t,θ):ℂ) *
      (wave o t θ^2 * test o t (wave o t θ)) := by
  rw [scalar,physical_eq (pose_valid ht _),smul_pow,Matrix.trace_smul,smul_eq_mul,
    A,(invariants _ (trace _)).1,coeff_eq (x := (t,θ)) ht]
  change _*(2*quad (data (pose o t θ))) = _
  rw [trace_quad ht]
  unfold wave test
  push_cast
  ring

theorem radial (ht : o.a ≤ t) :
    Cycle (fun θ => scalar o (t,θ)) (2*π) (angle o t) := by
  refine ⟨continuous_angle ht,winding o t,fun θ =>
    ⟨coeff o (t,θ)*‖test o t (wave o t θ)‖,?_,?_⟩⟩
  · exact mul_pos (coeff_pos (x := (t,θ)) ht) (norm_pos_iff.mpr
      (Complex.slitPlane_ne_zero (slit ht (phase_norm (pose_valid ht θ)).le)))
  rw [magnitude ht,Complex.ofReal_mul,mul_assoc,direction ht]

theorem Cycle.nonzero {f : ℝ → ℂ} {P : ℝ} {d : ℝ → ℝ} (h : Cycle f P d)
    (x : ℝ) : f x ≠ 0 := by
  obtain ⟨b,hb,he⟩ := h.value x
  rw [he]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') (Complex.exp_ne_zero _)

end
end Tidal.Circuit
