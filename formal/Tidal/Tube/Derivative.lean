import Tidal.Tube.Border

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! Differentiate only on the diagonal. There the cube root can be
eliminated before computing the slope. -/

def speed (x : ℝ) : ℝ :=
  let q := 1+x
  9*q*(q^2+2)*(2*q^2+1)/(2*(q^2-1)^4)

variable {x v : ℝ}

theorem speed_pos (hx : x ∈ J) : 0 < speed x := by
  have ha := hx.1
  have hb := sub_pos.mpr (sq_range hx).1
  unfold speed
  positivity

theorem deriv_late (hx : x ∈ J) :
    HasDerivAt E (-(27*(1+x)*(2*(1+x)^2+1))/(2*((1+x)^2-1)^4)) x := by
  have h := (((hasDerivAt_id' x).const_add 1).pow 2)
  have ha := sub_pos.mpr (sq_range hx).1
  have he := (h.const_mul 27).div (((h.sub_const 1).pow 3).const_mul 4) (by dsimp; positivity)
  convert! he using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem gradient (hx : x ∈ J) (he : HasDerivAt E v x) :
    HasDerivAt (F x) (-(((1+x)^2+2)/3)*v) x := by
  have hp : 0 < P x := by linarith [P_ge hx]
  have ha := one_pos.trans (E_gt hx)
  have h : P x*E x/4 ≠ 0 := by positivity
  have hr := (((he.const_mul (P x)).div_const 4).rpow_const
    (p := 1/3) (.inl h)).const_mul 3
  have hd : 3*(P x*E x/4)^(1/3:ℝ) = ((1+x)^2-1)*E x := by
    have hz := diagonal hx
    unfold F Calibration.residual root at hz
    have hg : P x = (1+x)^2*E x := graph _
    linear_combination hg - hz
  convert! (he.const_sub (P x)).sub hr using 1
  rw [Real.rpow_sub_one h]
  field_simp
  linear_combination v * hd

theorem derivative (hx : x ∈ J) : HasDerivAt (F x) (speed x) x := by
  convert! gradient hx (deriv_late hx) using 1
  unfold speed
  ring

end
end Tidal.Tube
