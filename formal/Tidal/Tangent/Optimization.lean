import Tidal.Tangent.Envelope

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

/-- A maximizing direction in the tangent hyperplane. -/
def radial (W : Mat) (t : ℂ) := normal Wᴴ (-t)

theorem TangentShape.ray (hw : TangentShape V W) (t : ℂ) :
    Tide (radial W t) ∧ Matrix.trace (radial W t*V) = 0 ∧
      Matrix.trace (radial W t*Vᴴ) = 0 ∧ Matrix.trace (W*radial W t) = (power W:ℂ) := by
  have hh : Matrix.trace (Wᴴ*V) = 0 := by
    rw [Matrix.trace_mul_comm,← Matrix.conjTranspose_conjTranspose V,
      ← Matrix.conjTranspose_mul,Matrix.trace_conjTranspose,hw.hermitian,star_zero]
  have hb : Matrix.trace (Wᴴ*Vᴴ) = 0 := by
    rw [Matrix.trace_mul_comm,← Matrix.conjTranspose_mul,Matrix.trace_conjTranspose,
      hw.bilinear,star_zero]
  refine ⟨Critical.valid hw.tide.adjoint _,?_,?_,?_⟩
  · simp only [radial,normal,Matrix.conjTranspose_conjTranspose,sub_mul,Matrix.trace_sub,
      Matrix.smul_mul,Matrix.trace_smul,hw.bilinear,hh,smul_zero,sub_zero]
  · simp only [radial,normal,Matrix.conjTranspose_conjTranspose,sub_mul,Matrix.trace_sub,
      Matrix.smul_mul,Matrix.trace_smul,hw.hermitian,hb,smul_zero,sub_zero]
  rw [radial,normal,Matrix.conjTranspose_conjTranspose,mul_sub,Matrix.trace_sub,
    Matrix.mul_smul,Matrix.trace_smul,← sq,← invariant,hw.null,smul_zero,sub_zero,
    Matrix.trace_mul_comm,Optics.trace_power]

theorem radial_eq (hw : TangentShape V W) (ht : ‖t‖ < 1) :
    power (radial W t) = (1+‖t‖^2)*power W ∧
    invariant (radial W t) = -2*t*power W := by
  have hh : invariant Wᴴ = 0 := by rw [adjoint,hw.null,star_zero]
  rw [radial,normal_power hh ht,Critical.quadratic hh,power_adjoint]
  exact ⟨rfl,by ring⟩

def angle (t : ℂ) := 3/2+‖t‖^2/(1-‖t‖^2)
def scale (M W : Mat) (t : ℂ) := √(clearance M^2/((1-‖t‖^2)*power W))
def direction (M W : Mat) (t : ℂ) := (scale M W t:ℂ) • radial W t

theorem scale_sq (h : Ray M V t) (hw : TangentShape V W) :
    scale M W t^2*((1-‖t‖^2)*power W) = clearance M^2 := by
  have hp := mul_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) h.slope
    (by decide : 2 ≠ 0))) hw.positive
  rw [scale,sq_sqrt (by positivity),div_mul_cancel₀ _ hp.ne']

end
end Tidal.Tangent
