import Tidal.Precision.Sensor

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Critical
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {V M N : Mat} {t z : ℂ} {s r : ℝ}

def third (V : Mat) := Matrix.trace (V^3)
def mixed (V : Mat) := Matrix.trace (V^2*Vᴴ)

def normal (V : Mat) (z : ℂ) := V - (-z) • Vᴴ

theorem original (h : M-V = t • Vᴴ) : normal V t = M := by
  rw [normal,neg_smul,← h]
  abel

theorem valid (h : Tide V) (t : ℂ) : Tide (normal V t) :=
  h.sub (h.adjoint.scale _)

theorem quadratic (h : invariant V = 0) (z : ℂ) :
    invariant (normal V z) = 2*z*power V := by
  rw [normal,subtract_adjoint,h,star_zero]
  ring

theorem linear (h : invariant V = 0) (he : M-V = t • Vᴴ) (s : ℝ) :
    invariant (normal V (s*t)) = s*invariant M := by
  rw [quadratic h,← original he,quadratic h]
  ring

theorem cubic (V : Mat) (z : ℂ) :
    third (normal V z) = third V + 3*z*mixed V +
      3*z^2*star (mixed V) + z^3*star (third V) := by
  have hm : star (mixed V) = Matrix.trace (V*Vᴴ^2) := by
    rw [mixed,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_pow]
  have hc : star (third V) = Matrix.trace (Vᴴ^3) := by
    rw [third,← Matrix.trace_conjTranspose,Matrix.conjTranspose_pow]
  rw [hm,hc,third,normal]
  have hh := cubic_sub V ((-z) • Vᴴ)
  simp only [smul_pow,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at hh
  unfold third mixed
  linear_combination hh

end
end Tidal.Critical
