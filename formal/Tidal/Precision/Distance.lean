import Tidal.Precision.Projection

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical

variable {M V N : Mat} {t : ℂ}

theorem distance (hv : invariant V = 0) (he : M - V = t • Vᴴ)
    (ht : ‖t‖^2*(power M + slack M) = power M - slack M) :
    power (M - V) = (power M - slack M)/2 := by
  have h : M = V - (-t) • Vᴴ := by rw [neg_smul,← he]; abel
  have hp : power M = (1+‖t‖^2)*power V := by
    conv => lhs; rw [h,power_sub,power_smul,norm_neg,power_adjoint,Matrix.mul_smul,
      Matrix.trace_smul,smul_eq_mul,← sq,← invariant,adjoint,hv,star_zero,mul_zero,Complex.zero_re]
    ring
  have hk : power V = (power M + slack M)/2 := by
    apply mul_left_cancel₀ (show 1 + ‖t‖^2 ≠ 0 by positivity)
    linear_combination -hp - ht/2
  rw [he,power_smul,power_adjoint,hk,← mul_div_assoc,ht]

/-- At the projection the cross term is bounded by the slope of
the normal times the sum of two quadratic errors. -/
theorem gap (hv : invariant V = 0) (he : M - V = t • Vᴴ) (N : Mat) :
    (1-‖t‖)*power (N-V) ≤ power (M-N) - power (M-V) + ‖t‖*‖invariant N‖ := by
  have hc : 2 * Matrix.trace (V*(N-V)) = invariant N - invariant (N-V) := by
    rw [invariant_sub,hv,mul_sub,Matrix.trace_sub,Matrix.trace_mul_comm N V,
      ← sq,← invariant,hv]
    ring
  have ha := Complex.re_le_norm (star t * (invariant N-invariant (N-V)))
  rw [norm_mul,norm_star,← hc] at ha
  rw [← mul_assoc,mul_comm (star t),mul_assoc,two_mul,Complex.add_re,hc] at ha
  have hb := ha.trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add_right (shadow _) _)) (norm_nonneg t))
  conv => rhs; lhs; lhs; rw [show M-N = (M-V) - (N-V) by abel,power_sub,he,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,Matrix.smul_mul,
    Matrix.trace_smul,smul_eq_mul]
  rw [he]
  linarith

/-- Relative distance to the singular set of the rational formula for S. -/
def radius (M : Mat) := √((power M - slack M)/(2 * power M))

theorem slack_bound (M : Mat) : slack M ≤ power M := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨pos M,sub_le_self _ (sq_nonneg _)⟩

theorem radius_sq (h : 0 < power M) :
    radius M ^ 2 = (power M - slack M)/(2 * power M) :=
  Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (slack_bound _)) (by positivity))

theorem size (h : 0 < power M) (he : power (M-V) = (power M - slack M)/2) :
    weight (M-V) = radius M * weight M := by
  rw [weight,weight,radius,← Real.sqrt_mul (div_nonneg
    (sub_nonneg.mpr (slack_bound M)) (by positivity)),he,← div_div]
  rw [div_mul_cancel₀ _ h.ne']

/-- The closest report with vanishing denominator is itself an admissible
pair of tides. It is the unique minimizer among *all* complex matrices. -/
theorem Tide.nearest (p : Tide M) (he : Outside (special M)) :
    ∃ V : Mat, Tide V ∧ invariant V = 0 ∧ weight (M-V) = radius M * weight M ∧
      ∀ N : Mat, invariant N = 0 → weight (M-N) ≤ weight (M-V) → N = V := by
  obtain ⟨V,t,hv,h0,ht,hu,hd⟩ := projection p (p.strict he)
  refine ⟨V,hv,h0,size ((signal he).trans (p.strict he)) (distance h0 ht hd),?_⟩
  intro N hn hw
  have hd := gap h0 ht N
  rw [hn,norm_zero,mul_zero,add_zero] at hd
  rw [weight,weight,sqrt_le_sqrt_iff (pos _)] at hw
  apply sub_eq_zero.mp
  apply vanishes
  exact (pos _).antisymm' (nonpos_of_mul_nonpos_right (hd.trans (sub_nonpos.mpr hw))
    (sub_pos.mpr hu))

theorem slack_sq (M : Mat) : slack M ^ 2 = power M ^ 2 - ‖invariant M‖^2 :=
  Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (shadow M) _))

theorem bounds (h : 0 < power M) : 0 ≤ radius M ∧ contrast M / 2 ≤ radius M ∧
    radius M ≤ contrast M ∧ contrast M ^ 2 = 4 * radius M ^ 2 * (1-radius M ^ 2) := by
  have hp : 0 ≤ radius M := Real.sqrt_nonneg _
  have hq : 0 ≤ contrast M := div_nonneg (norm_nonneg _) h.le
  have h₁ : radius M ^ 2 ≤ 1/2 := by
    rw [radius_sq h]
    field_simp
    exact sub_le_self _ (Real.sqrt_nonneg _)
  have he : contrast M ^ 2 = 4 * radius M ^ 2 * (1-radius M ^ 2) := by
    rw [radius_sq h,contrast]
    field_simp
    linear_combination 4 * slack_sq M
  refine ⟨hp,?_,?_,he⟩
  · nlinarith [sq_nonneg (radius M ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (radius M))]

theorem formula (h : 0 < power M) :
    radius M = contrast M / √(2*(1+√(1-contrast M^2))) := by
  have hc : √(1-contrast M^2) = slack M / power M := by
    rw [contrast,div_pow,show (1:ℝ) = power M^2/power M^2 from
      (div_self (pow_ne_zero 2 h.ne')).symm,← sub_div,Real.sqrt_div
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (shadow M) 2)),Real.sqrt_sq h.le]
    rfl
  have hd : 0 < 2*(1+√(1-contrast M^2)) := by positivity
  have h₁ : 0 ≤ radius M := Real.sqrt_nonneg _
  have h₂ : 0 ≤ contrast M := div_nonneg (norm_nonneg _) h.le
  apply (sq_eq_sq₀ h₁ (div_nonneg h₂ (Real.sqrt_nonneg _))).mp
  rw [radius_sq h,div_pow,Real.sq_sqrt hd.le,hc,contrast]
  have hs : 0 ≤ slack M := Real.sqrt_nonneg _
  field_simp
  linear_combination -(slack_sq M)

end
end Tidal.Precision
