import Tidal.Projection.Foot
import Tidal.Guard.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

/-- A squared cubic amplitude inferred from five real readings. -/
def model (M : Mat) (fast : Prop) :=
  if fast then 9*(power (M^2)/power M)^3 else (base M)^3/3

def defect (M : Mat) (fast : Prop) :=
  ‖third (foot M)‖^2/model M fast - 1

theorem slack_scale (M : Mat) (c : ℂ) : slack (c • M) = ‖c‖^2*slack M := by
  apply (sq_eq_sq₀ (show 0 ≤ slack (c • M) from sqrt_nonneg _)
    (mul_nonneg (sq_nonneg _) (show 0 ≤ slack M from sqrt_nonneg _))).mp
  rw [slack_sq,mul_pow,slack_sq,invariant_smul,power_smul,norm_mul,norm_pow]
  ring

theorem foot_scale (M : Mat) (hc : c ≠ 0) : foot (c • M) = c • foot M := by
  have hr := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hb : base (c • M) = ‖c‖^2*base M := by
    rw [base,power_smul,slack_scale,base]; ring
  have ht : slope (c • M) * star c = c * slope M := by
    rw [slope,slope,power_smul,invariant_smul,slack_scale,← mul_add,Complex.ofReal_mul,
      div_mul_eq_mul_div,show c^2*invariant M*star c = ↑(‖c‖^2)*(c*invariant M) from by
        rw [Complex.star_def,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]; ring,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr),mul_div_assoc]
  rw [foot,hb,slack_scale,mul_div_mul_left _ _ hr,Matrix.conjTranspose_smul,smul_smul,ht,
    mul_smul,← smul_sub,smul_comm,foot]

theorem third_scale (M : Mat) (c : ℂ) : third (c • M) = c^3 * third M := by
  rw [Critical.third,smul_pow,Matrix.trace_smul,smul_eq_mul,Critical.third]

theorem model_scale (M : Mat) (fast : Prop) (hc : c ≠ 0) :
    model (c • M) fast = (‖c‖^2)^3*model M fast := by
  unfold model
  split
  · rw [smul_pow,power_smul,power_smul,norm_pow,
      show (‖c‖^2)^2*power (M^2) = ‖c‖^2*(‖c‖^2*power (M^2)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)),mul_div_assoc,mul_pow]
    ring
  rw [base,power_smul,slack_scale,base]
  ring

theorem defect_scale (M : Mat) (fast : Prop) (hc : c ≠ 0) :
    defect (c • M) fast = defect M fast := by
  rw [defect,foot_scale M hc,third_scale,norm_mul,norm_pow,mul_pow,← pow_mul,
    mul_comm (3:ℕ),pow_mul,model_scale M fast hc,
    mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hc))),defect]

end
end Tidal.Projection
