import Tidal.Tube.Slice

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! The substitution r=(1+x)^2 makes the thin limit a rational integral.
Use a primitive vanishing at 1 to evaluate it without numerical quadrature. -/

def rational (r : ℝ) := 4*(r-1)^4/(r^2*(r+2)*(2*r+1))
def primitive (r : ℝ) := 2*r+27*log (2*r+1)-27*log (r+2)-13*log r-2/r

theorem primitive_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt primitive (rational r) r := by
  have h := hasDerivAt_id' r
  have h₁ := (((h.const_mul 2).add_const 1).log (by dsimp; positivity)).const_mul 27
  have h₂ := ((h.add_const 2).log (by dsimp; positivity)).const_mul 27
  have h₃ := (h.log hr.ne').const_mul 13
  have h₄ := (hasDerivAt_const r (2:ℝ)).div h hr.ne'
  convert! ((((h.const_mul 2).add h₁).sub h₂).sub h₃).sub h₄ using 1
  unfold rational
  field_simp
  ring

def factor := 18 * log 2^2
def integrand (x : ℝ) := rational ((1+x)^2) * (2*(1+x)) / factor

theorem integrand_eq {x : ℝ} (hx : x ∈ J) :
    gaussWeight x * density x = integrand x := by
  have ht := sub_pos.mpr (sq_range hx).1
  have h := hx.1
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  unfold integrand density speed gaussWeight factor rational
  dsimp only
  field_simp
  ring

theorem evaluate :
    ∫ x in (0:ℝ)..1, integrand x = primitive 4 / factor := by
  let f := fun x => primitive ((1+x)^2)/factor
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt f (integrand x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have ha := hx.1
    have he := ((hasDerivAt_id' x).const_add 1).pow 2
    simpa [integrand,f,Function.comp_def] using
      ((primitive_deriv (show 0 < (1+x)^2 by positivity)).comp x he).div_const factor
  have hc : ContinuousOn integrand (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have ha := hx.1
    apply ContinuousAt.continuousWithinAt
    unfold integrand rational
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have h : primitive 1 = 0 := by norm_num [primitive]
  norm_num [f,h]

end
end Tidal.Tube
