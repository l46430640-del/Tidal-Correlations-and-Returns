import Tidal.Surge.Magnetic
import Tidal.Surge.Ratio

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Circuit
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Tides Rigidity
variable {o : Orbit} {t θ x y c d b : ℝ} {z : ℂ}

/-- The quadratic pencil at a real test parameter still contains
the two off-diagonal twist entries. -/
theorem positive (ht : o.a ≤ t) (x : ℝ) :
    o.φ t*o.e t ≤ a₀ o t+a₁ o t*x+a₂ o t*x^2 := by
  let u : Input ℝ := ⟨o.n t,o.h t,√(o.φ t),o.p t,o.j t,wall o t,x⟩
  let m := pencil u
  have he := (pose_valid ht 0).2.1
  have hh := polynomial (R := ℝ) x (C := wall o t) he
  change quad u = a₀ o t+a₁ o t*x+a₂ o t*x^2 at hh
  have hx : m.xb^2+m.yb^2 = o.φ t*o.e t := by
    simp only [m,u,pencil,mul_pow,neg_sq,Orbit.e,sq_sqrt (o.φpos ht).le]
    ring
  have hs : m.xx+m.yy+m.bb = 0 := Tides.trace u
  rw [← hh,← hx]
  change _ ≤ m.xx^2-(m.yy*m.bb-m.yb^2)+m.xy^2+m.xb^2
  linarith only [sq_nonneg m.xy,sq_nonneg m.xx,sq_nonneg m.yy,sq_nonneg m.bb,
    congrArg (fun r => r^2) (show m.yy+m.bb = -m.xx by linarith only [hs])]

def test (o : Orbit) (t : ℝ) (z : ℂ) :=
  (a₀ o t:ℂ)+a₁ o t*z+a₂ o t*z^2

theorem real_pos (ht : o.a ≤ t) (x : ℝ) : 0 < a₀ o t+a₁ o t*x+a₂ o t*x^2 :=
  (mul_pos (o.φpos ht) (Surge.positive ht)).trans_le (positive ht x)

theorem slit (ht : o.a ≤ t) (hz : ‖z‖ ≤ 1) :
    test o t z ∈ Complex.slitPlane := by
  by_cases h : (test o t z).im = 0
  · left
    have he : (a₁ o t+2*a₂ o t*z.re)*z.im = 0 := by
      simp only [test,sq,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
        Complex.ofReal_re,zero_mul,add_zero,zero_add] at h
      linarith only [h]
    simp only [test,sq,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    rcases mul_eq_zero.mp he with ha|ha
    · have hs : z.re^2+z.im^2 ≤ 1 := by
        rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
        simpa using pow_le_pow_left₀ (norm_nonneg _) hz 2
      have hd : 0 ≤ a₂ o t := by unfold a₂; positivity
      have hu : a₂ o t < a₀ o t := Surge.dominance ht
      linarith only [congrArg (· * z.re) ha,hu,mul_le_mul_of_nonneg_left hs hd]
    simpa only [ha,zero_mul,sub_zero,sq] using real_pos ht z.re
  exact .inr h

theorem nonzero (ht : o.a ≤ t) (θ : ℝ) : quad (data (pose o t θ)) ≠ 0 := by
  rw [trace_quad ht]
  exact Complex.slitPlane_ne_zero (slit ht (phase_norm (pose_valid ht θ)).le)

theorem regular (ht : o.a ≤ t) (θ : ℝ) : scalar o (t,θ) ≠ 0 :=
  (physical_nonzero (pose_valid ht θ) (lapse_pos ht θ)).mpr (nonzero ht θ)

end
end Tidal.Circuit
