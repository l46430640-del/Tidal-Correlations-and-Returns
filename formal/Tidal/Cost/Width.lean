import Tidal.Cost.Logarithms

open Set Filter Topology Real
namespace Tidal.Cost
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data Flux

open Precision

/-- The absolute, as opposed to relative, distance to `tr M² = 0`. -/
def clearance (M : Mat) := Precision.radius M * weight M

theorem clearance_nonneg (M : Mat) : 0 ≤ clearance M :=
  mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

theorem clearance_sq (M : Mat) : clearance M ^ 2 = (power M - slack M)/2 := by
  rw [clearance,mul_pow,square]
  rcases (pos M).eq_or_lt with h|h
  · have hs : 0 ≤ slack M := sqrt_nonneg _
    rw [← h,mul_zero]
    linarith [slack_bound M]
  rw [radius_sq h]
  field_simp

def side (M : Mat) (z : ℂ) := weight (M - z • Mᴴ)

theorem side_sq (M : Mat) {z : ℂ} (hz : ‖z‖ = 1) :
    side M z ^ 2 = 2 * (power M - (z * star (invariant M)).re) := by
  rw [side,square,power_sub,power_smul,power_adjoint,hz,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,← sq,← Precision.invariant,adjoint]
  ring

theorem phase_choice (w : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z * star w).re = ‖w‖ := by
  by_cases h : w = 0
  · exact ⟨1,by simp,by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  refine ⟨w / ↑‖w‖,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']
  rw [div_mul_eq_mul_div,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div,Complex.ofReal_re,sq,mul_div_cancel_right₀ _ hp.ne']

def width (M : Mat) (z : ℂ) := |side M (-z) - side M z|

theorem product_eq (M : Mat) {z : ℂ} (hz : ‖z‖ = 1) :
    (side M (-z) * side M z) ^ 2 = 4 * (power M ^ 2 - (z * star (invariant M)).re ^ 2) := by
  rw [mul_pow,side_sq M ((norm_neg z).trans hz),side_sq M hz,neg_mul,Complex.neg_re]
  ring

theorem side_sum (M : Mat) {z : ℂ} (hz : ‖z‖ = 1) :
    side M (-z) ^ 2 + side M z ^ 2 = 4 * power M := by
  rw [side_sq M ((norm_neg z).trans hz),side_sq M hz,neg_mul,Complex.neg_re]
  ring

theorem max_width (M : Mat) : IsGreatest {w | ∃ z : ℂ, ‖z‖ = 1 ∧ w = width M z}
    (√8 * clearance M) := by
  have ha : 0 ≤ √8 * clearance M := mul_nonneg (sqrt_nonneg _) (clearance_nonneg _)
  have hb (z : ℂ) : 0 ≤ side M (-z) * side M z := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hc : 0 ≤ 2 * slack M := mul_nonneg two_pos.le (sqrt_nonneg _)
  have h : (√8 * clearance M)^2 = 4 * (power M - slack M) := by
    rw [mul_pow,sq_sqrt (by norm_num),clearance_sq]
    ring
  constructor
  · obtain ⟨z,hz,he⟩ := phase_choice (invariant M)
    have hd : side M (-z) * side M z = 2 * slack M := by
      rw [← sq_eq_sq₀ (hb z) hc,product_eq M hz,he,mul_pow,slack_sq]; norm_num
    refine ⟨z,hz,(sq_eq_sq₀ ha (abs_nonneg _)).mp ?_⟩
    rw [h,sq_abs]
    linear_combination -side_sum M hz + 2*hd
  rintro w ⟨z,hz,rfl⟩
  have hd : 2 * slack M ≤ side M (-z) * side M z := by
    have he := Complex.abs_re_le_norm (z * star (invariant M))
    rw [norm_mul,hz,one_mul,norm_star] at he
    rw [← sq_le_sq₀ hc (hb z),product_eq M hz,mul_pow,slack_sq]
    linarith [sq_le_sq.mpr (he.trans (le_abs_self _))]
  apply (sq_le_sq₀ (abs_nonneg _) ha).mp
  rw [h,sq_abs]
  linear_combination side_sum M hz + 2*hd

end
end Tidal.Cost
