import Tidal.Tangent.Cauchy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

def principal (W H : Mat) := 3*Matrix.trace (W*H)

def gain (M W : Mat) (t : ℂ) :=
  8*power W*‖t‖/((1-‖t‖^2)*‖invariant M‖^2)

theorem gain_pos (h : Ray M V t) (hw : TangentShape V W) : 0 < gain M W t := by
  have h₀ := hw.positive
  have h₁ := norm_pos_iff.mpr h.nonzero
  have h₂ := h.visible
  have h₃ : 0 < 1-‖t‖^2 := sub_pos.mpr (pow_lt_one₀ h₁.le h.slope (by decide))
  unfold gain
  positivity

/-- The scalar maximum is at three halves of the denominator floor. -/
theorem extremum (hx : 0 ≤ x) (hy : 0 ≤ y) :
    27*x^2*(y-x) ≤ 4*y^3 := by
  linarith only [mul_nonneg (sq_nonneg (2*y-3*x)) (show 0 ≤ y+3*x by positivity)]

theorem envelope (h : Ray M V t) (hw : TangentShape V W) (hs : 0 < s)
    (hr : 1-s ∈ Ico (0:ℝ) 1) (hd : weight (M-N) ≤ (1-s)*clearance M) :
    s^2 * (6*‖principal W (N-V)‖^2/‖invariant N‖^3) ≤ gain M W t/(1-s/2)^2 := by
  have h₀ := hw.positive
  have h₁ := norm_pos_iff.mpr h.nonzero
  have h₂ := h.visible
  have h₃ : 0 < 1-‖t‖^2 := sub_pos.mpr (pow_lt_one₀ h₁.le h.slope (by decide))
  have h₄ := norm_pos_iff.mpr (h.safe hr hd)
  have h₅ : 0 < 1-s/2 := by linarith only [hr.1]
  let a := s*(1-s/2)*‖invariant M‖
  have ha : (1-(1-s)^2)*clearance M^2 = ‖t‖*a := by
    unfold a
    linear_combination (s*(1-s/2))*h.power_id
  have hc := transfer h hw hd
  rw [ha,← mul_sub,← mul_assoc] at hc
  have hb := mul_le_mul_of_nonneg_left (extremum (x := a) (by unfold a; positivity) h₄.le)
    (mul_pos h₀ h₁).le
  have he := mul_le_mul_of_nonneg_left hc (sq_nonneg a)
  unfold a at hb he
  rw [principal,norm_mul,Complex.norm_ofNat,gain]
  have h₆ : 0 < 2-s := by linarith only [h₅]
  field_simp
  linarith only [hb,he]

end
end Tidal.Tangent
