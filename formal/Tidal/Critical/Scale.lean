import Tidal.Critical.Endpoint

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Critical
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {V M N : Mat} {t z : ℂ} {s r : ℝ}

open Cost
variable {D : ℝ → Guard.Reports} {P : ℝ → Mat}

/-- The leading coefficient for absolute error as the unused fraction
of the critical radius goes to zero. -/
def constant (M V : Mat) := 6*‖third V‖^2 / ‖invariant M‖^3

def response (M N : Mat) (s : ℝ) := s^3*‖special N-special M‖

theorem special_norm (M : Mat) : ‖special M‖ = 6*‖third M‖^2/‖invariant M‖^3 := by
  rw [special,norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_ofNat]
  rfl

variable (h : Ray M V t)
include h

theorem trial (hs : 0 < s) :
    s^3*‖special (along V t s)‖ = constant M (along V t s) := by
  have hn := h.visible.ne'
  rw [special_norm,along,linear h.null h.starts,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hs,constant]
  field_simp

theorem upper (hs : 1-s ∈ Ico (0:ℝ) 1) (hn : weight (M-N) ≤ (1-s)*clearance M) :
    s^3*‖special N‖ ≤ 6*‖third N‖^2 / ((1-s/2)*‖invariant M‖)^3 := by
  have hp : 0 < s := by linarith only [hs.2]
  have hd : 0 < 1-s/2 := by linarith only [hs.1]
  have hh : s*((1-s/2)*‖invariant M‖) ≤ ‖invariant N‖ := by
    linarith only [h.lower hn]
  have ht := h.visible
  rw [special_norm]
  calc
    _ ≤ s^3 * (6*‖third N‖^2 / (s*((1-s/2)*‖invariant M‖))^3) := by gcongr
    _ = _ := by field_simp

end
end Tidal.Critical
