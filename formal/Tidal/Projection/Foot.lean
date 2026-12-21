import Tidal.Critical.Relative

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

def base (M : Mat) := (power M+slack M)/2
def slope (M : Mat) := invariant M/(↑(power M+slack M):ℂ)
def foot (M : Mat) := (↑(base M/slack M):ℂ) • (M-slope M • Mᴴ)

theorem data (hn : invariant V = 0) (he : M-V = t • Vᴴ) (ht : ‖t‖ < 1) :
    power M = (1+‖t‖^2)*power V ∧ invariant M = 2*t*power V ∧
    slack M = (1-‖t‖^2)*power V ∧ base M = power V := by
  have hp : power M = (1+‖t‖^2)*power V := by
    rw [← Critical.original he,Critical.normal,power_sub,power_smul,norm_neg,power_adjoint,
      Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,← sq,← Precision.invariant,adjoint,
      hn,star_zero,mul_zero,Complex.zero_re]
    ring
  have hq := (congrArg invariant (Critical.original he).symm).trans (Critical.quadratic hn t)
  have hb := pos V
  have hh : 0 < 1-‖t‖^2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ht (by decide))
  have hs : slack M = (1-‖t‖^2)*power V := by
    apply (sq_eq_sq₀ (show 0 ≤ slack M from sqrt_nonneg _) (mul_nonneg hh.le hb)).mp
    rw [slack_sq,hp,hq,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hb]
    ring
  exact ⟨hp,hq,hs,by rw [base,hp,hs];ring⟩

theorem restore (hn : invariant V = 0) (he : M-V = t • Vᴴ) (ht : ‖t‖ < 1) (hm : 0 < power M) :
    slope M = t ∧ foot M = V := by
  obtain ⟨hp,hq,hs,hb⟩ := data hn he ht
  have hv := pos_of_mul_pos_right (hp ▸ hm : 0 < (1+‖t‖^2)*power V)
    (show 0 ≤ 1+‖t‖^2 by positivity)
  have ht' : 0 < 1-‖t‖^2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ht (by decide))
  have hu : slope M = t := by
    rw [slope,hq,show power M+slack M = 2*power V from by linarith only [hp,hs],
      Complex.ofReal_mul,Complex.ofReal_ofNat]
    have := Complex.ofReal_ne_zero.mpr hv.ne'
    field_simp
  refine ⟨hu,?_⟩
  have hw : M-t • Mᴴ = Complex.ofReal (1-‖t‖^2) • V := by
    rw [← Critical.original he,Critical.normal,neg_smul,sub_neg_eq_add,
      Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,
      smul_add,smul_smul,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
    abel
  rw [foot,hu,hw,smul_smul,← Complex.ofReal_mul,hb,hs,
    div_mul_eq_mul_div,mul_comm (power V),div_self (mul_pos ht' hv).ne',Complex.ofReal_one,one_smul]

theorem identify (h : Ray M V t) : foot M = V :=
  (restore h.null h.starts h.slope (h.visible.trans_le (shadow _))).2

theorem projected (h : ‖invariant M‖ < power M) :
    invariant (foot M) = 0 ∧ power (foot M) = base M := by
  obtain ⟨V,t,_,hn,he,ht,_⟩ := project h
  rw [(restore hn he ht ((norm_nonneg _).trans_lt h)).2]
  exact ⟨hn,(data hn he ht).2.2.2.symm⟩

end
end Tidal.Projection
