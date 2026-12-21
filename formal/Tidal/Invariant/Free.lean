import Tidal.Invariant.Pencil

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Invariant
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped ContDiff Classical
variable {o : Orbit} {n m p J W H E φ A B C F x y t θ : ℝ} {z : ℂ}

/-- The free comparison parameter in the invariant bound can be
chosen afresh on each slice. -/
theorem test (ht : o.a ≤ t) (hz : ‖z‖ = 1) (hx : 0 < x) (hu : x ≤ o.φ t+3*o.R t^2) :
    x*o.e t*√(o.φ t/(3*o.e t+x)) ≤ ‖Circuit.test o t z‖ := by
  have he := Surge.positive ht
  have hf := o.φpos ht
  have hd := (mul_le_mul_of_nonneg_right hu he.le).trans (Surge.separation ht).le
  have h := comparison hz (show 0 < a₂ o t by unfold a₂; positivity)
    (mul_pos hx he) hd (mul_pos hf he) (Circuit.positive ht)
  change (x*o.e t)^2*(o.φ t*o.e t) ≤ (3*o.e t^2+x*o.e t)*‖Circuit.test o t z‖^2 at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow _ (√_),sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ he
  linarith only [h]

theorem free (ht : o.a ≤ t) (hx : 0 < x) (hu : x ≤ o.φ t+3*o.R t^2) (θ : ℝ) :
    x*o.e t*√(o.φ t/(3*o.e t+x)) ≤ 8*lapse o t θ^4*‖scalar o (t,θ)‖ := by
  rw [magnitude ht]
  exact test ht (Tides.phase_norm (pose_valid ht _)) hx hu

end
end Tidal.Invariant
