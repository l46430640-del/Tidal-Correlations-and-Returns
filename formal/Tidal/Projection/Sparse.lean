import Tidal.Projection.Pole
import Tidal.Dial.Orientation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

/-- Three squared moduli, up to a common factor, and two comparisons. -/
def shape (x y z : ℝ) (fast high : Prop) :=
  let s := x+y+z
  let C := (z-y)^2+(y-x)^2+(z-x)^2
  let a := if fast then (if high then z else x) else (s+√(s^2-2*C))/6
  a^3/(x*y*z)

def sparse (d : Readout.Reading) :=
  shape d.lo d.mid d.hi d.fast (d.lo+d.hi < 2*(d.V/d.P))

def large (M : Mat) := Dial.total M < 2*(power (M^2)/power M)

def estimate (M : Mat) :=
  shape (Dial.small M) (Dial.middle M) (Dial.large M) (Dial.fast M) (large M)

theorem sparse_eq {d : Readout.Reading} (hd : d.From M) (hq : 1 < Dial.q M) :
    sparse d = estimate M := by
  rw [hd.regular hq]
  rfl

theorem shape_scale {a : ℝ} (ha : 0 < a) (x y z : ℝ) (f g : Prop) :
    shape (a*x) (a*y) (a*z) f g = shape x y z f g := by
  have h₁ : (a*x+a*y+a*z)^2-2*((a*z-a*y)^2+(a*y-a*x)^2+(a*z-a*x)^2) =
      a^2*((x+y+z)^2-2*((z-y)^2+(y-x)^2+(z-x)^2)) := by ring
  unfold shape
  dsimp only
  rw [h₁,sqrt_mul (sq_nonneg _),sqrt_sq ha.le,
    show a*x*(a*y)*(a*z) = a^3*(x*y*z) from by ring]
  split
  · split <;> rw [mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ ha.ne')]
  rw [← mul_add,← mul_add,← mul_add,mul_div_assoc,mul_pow,mul_div_mul_left _ _
    (pow_ne_zero _ ha.ne')]

theorem large_scale (hc : c ≠ 0) (M : Mat) : large (c • M) ↔ large M := by
  have hp : 0 < ‖c‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hc)
  rw [large,Dial.total_eq,smul_pow,power_smul,norm_pow,power_smul,
    show (‖c‖^2)^2*power (M^2) = ‖c‖^2*(‖c‖^2*power (M^2)) by ring,
    mul_div_mul_left _ _ hp.ne',mul_div_assoc,mul_left_comm (2:ℝ),mul_lt_mul_iff_right₀ hp,large]

theorem estimate_scale (hc : c ≠ 0) (M : Mat) : estimate (c • M) = estimate M := by
  obtain ⟨hx,hz,hy⟩ := Dial.scale c M
  rw [estimate,hx,hy,hz,propext (large_scale hc M),propext (Dial.scaled hc M).2.2.2,
    shape_scale (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hc)),estimate]

theorem magnitude_scale (hc : c ≠ 0) (M : Mat) : magnitude (c • M) = magnitude M := by
  rw [magnitude,foot_scale _ hc,third_scale,third_scale,norm_mul,norm_mul,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr (pow_ne_zero _ hc)),magnitude]

end
end Tidal.Projection
