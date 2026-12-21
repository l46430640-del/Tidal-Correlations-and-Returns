import Tidal.Kinetic.Constant

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

def profile (q x : ℝ) := (x+(1-2*q^2)*arccos x/root x)/2
def rate (q x : ℝ) := root x^3-(1-2*q^2)*(root x-x*arccos x)
def slope (q x : ℝ) := rate q x/(2*root x^3)

theorem droot (h : x ∈ Ioo (-1:ℝ) 1) : HasDerivAt root (-x/root x) x := by
  have hp := sqrt_pos.mp (root_pos h)
  convert! ((((hasDerivAt_id' x).pow 2).const_sub 1).sqrt hp.ne') using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,root,Pi.pow_apply]
  ring

theorem dangle (h : x ∈ Ioo (-1:ℝ) 1) : HasDerivAt arccos (-(1/root x)) x :=
  hasDerivAt_arccos h.1.ne' h.2.ne

theorem drate (h : x ∈ Ioo (-1:ℝ) 1) (q : ℝ) :
    HasDerivAt (rate q) (-3*x*root x + (1-2*q^2)*arccos x) x := by
  have hp := root_pos h
  have hd := ((droot h).pow 3).sub
    (((droot h).sub ((hasDerivAt_id' x).mul (dangle h))).const_mul (1-2*q^2))
  apply hd.congr_deriv
  norm_num
  field_simp
  ring

theorem dprofile (h : x ∈ Ioo (-1:ℝ) 1) (q : ℝ) :
    HasDerivAt (profile q) (slope q x) x := by
  have hp := root_pos h
  have hd := ((hasDerivAt_id' x).add
    (((dangle h).const_mul (1-2*q^2)).div (droot h) hp.ne')).div_const 2
  apply hd.congr_deriv
  unfold slope rate
  field_simp
  ring

theorem ode (h : x ∈ Ioo (-1:ℝ) 1) (q : ℝ) :
    x*profile q x-(1-x^2)*slope q x = x^2-q^2 := by
  have hp := root_pos h
  unfold profile slope rate
  rw [← root_sq h]
  field_simp
  linear_combination -root x * root_sq h

end
end Tidal.Kinetic
