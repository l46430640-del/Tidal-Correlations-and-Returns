import Tidal.Passage.Estimate

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

/-- Evaluation only on events with nonzero imaginary part. -/
def quotient (z : ℂ) := -z.re/|z.im|

structure Peak (a : Train) (i : ℕ) (t θ : ℝ) : Prop extends Site a i t where
  away : sin θ ≠ 0
  inside : |Taub.offset θ| < width a i
  middle : Taub.ξ (a.o.s t) θ = 0

namespace Peak
variable (h : Peak a i t θ)
include h

theorem tilt_zero : tilt (a.o.s t) θ = 0 := (at_peak h.away h.middle).1
theorem spin_one : |spin (a.o.s t) θ| = 1 := (at_peak h.away h.middle).2

theorem orientation :
    8*lapse a.o t θ^4*|(Rigidity.scalar a.o (t,θ)).im| = 6*|cross a.o t| := by
  have hl := lapse_pos h.active θ
  have he := congrArg abs (peak_scalar h.active h.tilt_zero).2
  rw [abs_mul,abs_of_pos (by positivity : 0 < 8*lapse a.o t θ^4),abs_mul,abs_neg,
    h.spin_one,one_mul] at he
  exact he.trans (by
    rw [show Rigidity.a₁ a.o t = -6*cross a.o t by rfl,abs_mul,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ) < 6)])

theorem normal :
    |Optics.balance (observation a.o t θ)-magnetic (Q a i)| ≤ 28*err a i*ratio a i^2 := by
  rw [(peak_balance h.active h.tilt_zero).2]
  exact h.ratio_error

theorem positive : 0 < |cross a.o t| := by
  have hv := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) h.fraction_pos
  exact (div_pos_iff_of_pos_right h.amp_pos).mp hv

theorem measurable : (Rigidity.scalar a.o (t,θ)).im ≠ 0 := by
  intro he
  have hv := h.orientation
  rw [he,abs_zero,mul_zero] at hv
  linarith only [h.positive,hv]

theorem value : quotient (Rigidity.scalar a.o (t,θ)) = cal a.o t := by
  have hv := h.unit
  have he := h.wave
  have hh := a.o.hpos h.active
  have hc := h.positive
  have hl := lapse_pos h.active θ
  rw [quotient,← mul_div_mul_left _ _ (by positivity : 8*lapse a.o t θ^4 ≠ 0),
    h.orientation,mul_neg,(peak_scalar h.active h.tilt_zero).1,cal,energy,fraction,
    localRatio,amp]
  field_simp
  rw [sq_sqrt he.le]
  ring

theorem invariant :
    |quotient (Rigidity.scalar a.o (t,θ))-scalar (Q a i)| ≤ 20*err a i*ratio a i := by
  rw [h.value]
  exact h.mixed

end Peak

end
end Tidal.Passage
