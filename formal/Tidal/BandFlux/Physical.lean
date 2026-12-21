import Tidal.BandFlux.Roots

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


open Turn.State

theorem parameters (h : Good u) :
    2*n (atZero u)*(1+exp (u 3)) = |u 1| * (1+u 2^2*exp (u 3)) ∧
    φ (atZero u)*(1+exp (u 3))^2 = (|u 1| * (1-u 2^2))^2*exp (u 3) := by
  constructor
  · change 2*exp (log (u 1) - log 2 + log (1+u 2^2*exp (u 3)) - log (1+exp (u 3))) * _ = _
    rw [exp_sub,exp_add,exp_sub,exp_log_eq_abs h.1,exp_log (by norm_num),
      exp_log (by positivity),exp_log (by positivity)]
    field_simp
  · change exp (2*log (u 1)+2*log (1-u 2^2)+u 3-2*log (1+exp (u 3))) * _ = _
    rw [exp_sub,exp_add,exp_add,two_mul,exp_add,two_mul,exp_add,two_mul,exp_add,
      exp_log_eq_abs h.1,exp_log h.small,exp_log (by positivity)]
    field_simp

theorem recover (hz : x 1 = 0) (hp : x 2 ≠ 0) : atZero (coordinates x) = x := by
  obtain ⟨h₁,h₂⟩ := parameters (good hz hp)
  change 2*_* (1+exp (contrast x)) = |signed x| * (1+reading x^2*exp (contrast x)) at h₁
  change _ * (1+exp (contrast x))^2 = (|signed x| * (1-reading x^2))^2*exp (contrast x) at h₂
  rw [magnitude hz hp,density hz] at h₁
  rw [magnitude hz hp,twist hz] at h₂
  ext i
  fin_cases i
  · rfl
  · exact hz.symm
  · exact div_mul_cancel₀ _ (reading_eq hz (abs_pos.mpr hp)).1.1.ne'
  · exact exp_injective (mul_left_cancel₀ two_ne_zero
      (mul_right_cancel₀ (by positivity : 1+exp (contrast x) ≠ 0) h₁))
  exact exp_injective (mul_right_cancel₀ (by positivity : (1+exp (contrast x))^2 ≠ 0) h₂)

end
end Tidal.BandFlux
