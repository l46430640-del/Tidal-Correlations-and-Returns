import Tidal.Tangent.Envelope

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

variable (h : Ray M V t)
include h

theorem quadratic (hd : weight (M-N) ≤ clearance M) :
    weight (N-V)^2 ≤ ‖invariant N‖/(1-‖t‖) := by
  rw [le_div_iff₀ (sub_pos.mpr h.slope),mul_comm]
  exact (h.near hd).trans (mul_le_of_le_one_left (norm_nonneg _) h.slope.le)

theorem transverse (hd : weight (M-N) ≤ clearance M) :
    ‖Matrix.trace (V*(N-V))‖ ≤ ‖invariant N‖/(1-‖t‖) := by
  have hc : 2*Matrix.trace (V*(N-V)) = invariant N - invariant (N-V) := by
    rw [invariant_sub,h.null,mul_sub,Matrix.trace_sub,Matrix.trace_mul_comm N V,
      ← sq,← invariant,h.null]
    ring
  have ha : ‖invariant N‖ ≤ ‖invariant N‖/(1-‖t‖) :=
    (le_div_iff₀ (sub_pos.mpr h.slope)).mpr (mul_le_of_le_one_right
      (norm_nonneg _) (sub_le_self _ (norm_nonneg _)))
  have hb := quadratic h hd
  rw [square] at hb
  have hq := (shadow (N-V)).trans hb
  have ht := norm_sub_le (invariant N) (invariant (N-V))
  rw [← hc,norm_mul,Complex.norm_ofNat] at ht
  linarith only [ha,hq,ht]

omit h in
def loss (V : Mat) (t : ℂ) := (3*weight V+1+3*‖beta V‖)/(1-‖t‖)

theorem remainder (hf : Critical.third V = 0) (hd : weight (M-N) ≤ clearance M)
    (hn : weight (N-V) ≤ 1) :
    ‖Critical.third N-principal (part V) (N-V)‖ ≤ loss V t * ‖invariant N‖ := by
  have hi := cubic_residual V (V-N)
  have he : weight (V-N) = weight (N-V) := by rw [Precision.frobenius,Precision.frobenius,norm_sub_rev]
  rw [sub_sub_cancel,← Critical.third,← Critical.third,hf,sub_zero,he,← neg_sub N V,
    Matrix.mul_neg,Matrix.trace_neg,mul_neg,← sub_eq_add_neg] at hi
  have hh : Critical.third N - principal (part V) (N-V) =
      Critical.third N - 3*Matrix.trace (V^2*(N-V)) +
        3*beta V*Matrix.trace (V*(N-V)) := by
    rw [principal,part,sub_mul,Matrix.trace_sub,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
    ring
  rw [hh]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_ofNat,loss]
  have h₁ := quadratic h hd
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 3*weight V from
    mul_nonneg (by norm_num) (sqrt_nonneg _))
  have h₃ := mul_le_mul_of_nonneg_left (transverse h hd) (show 0 ≤ 3*‖beta V‖ by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hn (sq_nonneg (weight (N-V)))
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [hi,h₁,h₂,h₃,h₄]

end
end Tidal.Tangent
