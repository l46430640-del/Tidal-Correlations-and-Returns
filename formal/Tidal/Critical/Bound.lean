import Tidal.Critical.Sharp
import Tidal.Guard.Maximum

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Critical
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {V M N : Mat} {t z : ℂ} {s r : ℝ}

open Cost
variable (h : Ray M V t)
include h

theorem Ray.nonzero : t ≠ 0 := by
  intro ht
  have hx := h.positive
  rw [h.starts,ht,zero_smul,Precision.frobenius,norm_zero] at hx
  exact hx.false

theorem Ray.power_id : 2*clearance M ^ 2 = ‖t‖*‖invariant M‖ := by
  have hh : ‖invariant M‖ = 2*‖t‖*power V := by
    rw [← original h.starts,quadratic h.null,norm_mul,norm_mul,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Precision.pos _)]
  rw [hh,clearance,← h.distance,square,h.starts,power_smul,power_adjoint]
  ring

theorem Ray.lower (hd : weight (M-N) ≤ r*clearance M) :
    (1-r^2)*‖invariant M‖/2 ≤ ‖invariant N‖ := by
  have ha := (mul_nonneg (sub_nonneg.mpr h.slope.le) (Precision.pos _)).trans
    (gap h.null h.starts N)
  have he := pow_le_pow_left₀ (show 0 ≤ weight (M-N) from sqrt_nonneg _) hd 2
  rw [square,mul_pow] at he
  have hh : power (M-V) = clearance M^2 := by rw [← square,h.distance]; rfl
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h.nonzero)
  linarith only [ha,he,hh,h.power_id,congrArg (r^2*·) h.power_id]

theorem Ray.near (hd : weight (M-N) ≤ clearance M) :
    (1-‖t‖)*weight (N-V)^2 ≤ ‖t‖*‖invariant N‖ := by
  rw [square]
  refine (gap h.null h.starts N).trans (add_le_of_nonpos_left (sub_nonpos.mpr ?_))
  rw [← square,← square,h.distance]
  exact pow_le_pow_left₀ (sqrt_nonneg _) hd _

theorem Ray.visible : 0 < ‖invariant M‖ := by
  have h₀ : 0 < clearance M := h.positive.trans_eq h.distance
  exact pos_of_mul_pos_right ((mul_pos two_pos (sq_pos_of_pos h₀)).trans_eq h.power_id)
    (norm_nonneg _)

theorem Ray.safe (hr : r ∈ Ico (0:ℝ) 1) (hd : weight (M-N) ≤ r*clearance M) :
    invariant N ≠ 0 := by
  have hx := sub_pos.mpr (pow_lt_one₀ hr.1 hr.2 (by decide : 2 ≠ 0))
  exact norm_pos_iff.mp ((half_pos (mul_pos hx h.visible)).trans_le (h.lower hd))

end
end Tidal.Critical
