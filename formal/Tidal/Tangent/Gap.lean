import Tidal.Projection.Foot

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

/-- Exact positive quadratic form left by the curved denominator. -/
def energy (t : ℂ) (H : Mat) := power H + (star t*invariant H).re

theorem positive (ht : ‖t‖ < 1) (H : Mat) : 0 ≤ energy t H := by
  have ha := Complex.re_le_norm (-(star t*invariant H))
  rw [Complex.neg_re,norm_neg,norm_mul,norm_star] at ha
  unfold energy
  linarith only [ha.trans ((mul_le_of_le_one_left (norm_nonneg _)
    ht.le).trans (shadow H))]

theorem equality (hv : invariant V = 0) (he : M-V = t • Vᴴ) (N : Mat) :
    power (M-N) = power (M-V)+energy t (N-V)-(star t*invariant N).re := by
  have hc : 2*Matrix.trace (V*(N-V)) = invariant N - invariant (N-V) := by
    rw [invariant_sub,hv,mul_sub,Matrix.trace_sub,Matrix.trace_mul_comm N V,
      ← sq,← invariant,hv]
    ring
  conv => lhs; rw [show M-N = (M-V) - (N-V) by abel,power_sub,he,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,Matrix.smul_mul,
    Matrix.trace_smul,smul_eq_mul]
  rw [he,energy,show star t*invariant N = 2*(star t*Matrix.trace (V*(N-V)))+
    star t*invariant (N-V) by linear_combination -star t*hc,
    Complex.add_re,two_mul (star t*_ : ℂ),Complex.add_re]
  ring

theorem inside (h : Ray M V t) (hd : weight (M-N) ≤ r*clearance M) :
    energy t (N-V) + (1-r^2)*clearance M^2 ≤ ‖t‖*‖invariant N‖ := by
  have ha := pow_le_pow_left₀ (show 0 ≤ weight (M-N) from sqrt_nonneg _) hd 2
  have he : power (M-V) = clearance M^2 := by rw [← square,h.distance]; rfl
  rw [square,equality h.null h.starts,he,mul_pow] at ha
  have hb := Complex.re_le_norm (star t*invariant N)
  rw [norm_mul,norm_star] at hb
  linarith only [ha,hb]

end
end Tidal.Tangent
