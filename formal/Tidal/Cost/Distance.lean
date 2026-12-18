import Tidal.Cost.Width

open Set Filter Topology Real
namespace Tidal.Cost
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data Flux

open Precision
open scoped Matrix.Norms.Frobenius

theorem side_lipschitz (M N : Mat) (z : ℂ) :
    |side M z - side N z| ≤ side (M-N) z := by
  have he := abs_norm_sub_norm_le (M - z • Mᴴ) (N - z • Nᴴ)
  rw [sub_sub_sub_comm,← smul_sub,← Matrix.conjTranspose_sub] at he
  simpa only [side,Precision.frobenius] using he

theorem width_lipschitz (M N : Mat) {z : ℂ} (hz : ‖z‖ = 1) :
    width M z - width N z ≤ √8 * weight (M-N) := by
  refine (abs_sub_abs_le_abs_sub ..).trans ?_
  rw [sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add (side_lipschitz M N (-z))
    (side_lipschitz M N z)).trans ?_)
  have ha : 0 ≤ side (M-N) (-z) := sqrt_nonneg _
  have hb : 0 ≤ side (M-N) z := sqrt_nonneg _
  apply (sq_le_sq₀ (add_nonneg ha hb) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
  rw [mul_pow,sq_sqrt (Precision.pos _),sq_sqrt (by norm_num)]
  linear_combination 2 * side_sum (M-N) hz + sq_nonneg (side (M-N) (-z) - side (M-N) z)

/-- No symmetry, trace or nondegeneracy requirement on the reported matrix. -/
theorem lipschitz (M N : Mat) : |clearance M - clearance N| ≤ weight (M-N) := by
  have step (A B : Mat) : clearance A - clearance B ≤ weight (A-B) := by
    obtain ⟨z,hz,he⟩ := (max_width A).1
    have hw : width B z ≤ √8 * clearance B := (max_width B).2 ⟨z,hz,rfl⟩
    rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < √8 by positivity),mul_sub,he]
    exact (sub_le_sub_left hw _).trans (width_lipschitz A B hz)
  refine abs_sub_le_iff.mpr ⟨step M N,?_⟩
  simpa only [Precision.frobenius,norm_sub_rev N M] using step N M

end
end Tidal.Cost
