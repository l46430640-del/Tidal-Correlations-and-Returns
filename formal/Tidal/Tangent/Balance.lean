import Tidal.Tangent.Optimization

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

structure Optimal (M V W : Mat) (t : ℂ) (H : Mat) : Prop where
  valid : Tide H
  low : Matrix.trace (V*H) = 0
  high : Matrix.trace (Vᴴ*H) = 0
  size : power H = 2*(angle t-1)*clearance M^2
  even : invariant H = Complex.ofReal (3/2-angle t)*invariant M
  odd : 6*‖principal W H‖^2/‖(3/2:ℂ)*invariant M‖^3 = gain M W t

variable (h : Ray M V t) (hw : TangentShape V W)
include h hw

theorem size_direction : power (direction M W t) = 2*(angle t-1)*clearance M^2 := by
  have hp : 0 < 1-‖t‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) h.slope (by decide))
  rw [direction,power_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    (radial_eq hw h.slope).1,angle,← scale_sq h hw]
  field_simp
  ring

theorem even_direction :
    invariant (direction M W t) = Complex.ofReal (3/2-angle t)*invariant M := by
  have hq : invariant M = 2*t*power V :=
    (congrArg invariant (original h.starts).symm).trans (Critical.quadratic h.null _)
  have hx : clearance M^2 = ‖t‖^2*power V := by
    rw [clearance,← h.distance,square,h.starts,power_smul,power_adjoint]
  have hp : 0 < 1-‖t‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) h.slope (by decide))
  have he : scale M W t^2*power W = ‖t‖^2/(1-‖t‖^2)*power V := by
    field_simp
    linear_combination scale_sq h hw + hx
  rw [direction,invariant_smul,(radial_eq hw h.slope).2,hq,angle,sub_add_cancel_left,
    Complex.ofReal_neg]
  have ha := congrArg Complex.ofReal he
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow] at ha
  linear_combination -2*t*ha

theorem odd_direction :
    6*‖principal W (direction M W t)‖^2/‖(3/2:ℂ)*invariant M‖^3 = gain M W t := by
  have hp : 0 < 1-‖t‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) h.slope (by decide))
  have hi := h.visible
  have he : 2*scale M W t^2*((1-‖t‖^2)*power W) = ‖t‖*‖invariant M‖ := by
    rw [mul_assoc,scale_sq h hw,h.power_id]
  rw [principal,direction,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    (hw.ray t).2.2.2,norm_mul,norm_mul,norm_mul,norm_div,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hw.positive,mul_pow,mul_pow,sq_abs,gain]
  norm_num
  field_simp
  linarith only [congrArg (power W*·) he]

theorem optimum : Optimal M V W t (direction M W t) := by
  obtain ⟨hv,hl,hh,_⟩ := hw.ray t
  refine ⟨hv.scale _,?_,?_,size_direction h hw,even_direction h hw,odd_direction h hw⟩
  · rw [direction,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_mul_comm,hl,smul_zero]
  rw [direction,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_mul_comm,hh,smul_zero]

end
end Tidal.Tangent
