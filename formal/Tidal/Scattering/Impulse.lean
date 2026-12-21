import Tidal.Scattering.Horizon

open Set Filter Topology Real
namespace Tidal.Scattering
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness MeasureTheory
open scoped Classical

/-! The drift after subtracting the final connection. Control the numerator
before dividing by the mass shell; the bound survives arbitrary boosts. -/

variable {o : Orbit} {t : ℝ}

private theorem polar_sine {b : Sky} (hb : b.good) (x : ℝ) : b.R*(sin x)^2 ≤ b.F x := by
  have h : b.R*|sin x| ≤ b.F x := by
    rw [← sq_le_sq₀ (mul_nonneg hb.1.le (abs_nonneg _)) (F_pos x hb).le,mul_pow,sq_abs,F_eq]
    have hi : (b.C-b.J*cos x)^2-b.R^2*sin x^2 = (b.C*cos x-b.J)^2 := by
      linear_combination (1-cos x^2)*b.C_eq - b.R^2*sin_sq_add_cos_sq x
    linarith only [hi,sq_nonneg (b.C*cos x-b.J)]
  have hs := abs_sin_le_one x
  rw [← sq_abs (sin x),pow_two]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (abs_nonneg _) hs) hb.1.le).trans h

private theorem angular_sq {r z s : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hp : r*s^2 ≤ z) (hs : s^2 ≤ 1) (m k : ℝ) :
    ((r/2+m^2*z)^2+(k*m)^2)*s^2 ≤ (1/4+m^2)*(r*z+(m*z)^2+k^2) := by
  have he := mul_le_mul_of_nonneg_left hp hr
  have ha := mul_le_of_le_one_right
    (show 0 ≤ m^2*(r*z+(m*z)^2+k^2) by positivity) hs
  linarith only [he,ha,sq_nonneg (m*z),sq_nonneg k]

private theorem slope_sq {b : Sky} (a : Mark) (x : ℝ) (hb : b.good) :
    (b.slope a x)^2 ≤ b.mass a x*((1/4+a.m^2)*b.φ*(b.J^2+b.P^2)) := by
  have hs : sin x^2 ≤ 1 := by linarith [sin_sq_add_cos_sq x,sq_nonneg (cos x)]
  have ha := angular_sq hb.1.le (F_pos x hb).le (polar_sine hb x) hs a.m (b.L a x)
  have ht := mul_le_mul_of_nonneg_right ha (show 0 ≤ b.φ^2*(b.J^2+b.P^2) by positivity)
  unfold Sky.slope Sky.mass
  linarith only [ht,sq_nonneg (b.φ*sin x*((b.R/2+a.m^2*b.F x)*b.P + b.L a x*a.m*b.J))]

/-- The wave energy and the oscillating part of the connection use
the same part of the constraint. -/
theorem coupled (ht : o.a ≤ t) {z : ℝ}
    (hz : z^2 ≤ o.n t^2*(4*o.n t^2+2*o.φ t)) :
    o.φ t*(o.j t^2+o.p t^2)+z^2 ≤ 4*(o.n t*o.h t)^2 := by
  have hs : 4*(o.n t*o.h t) = 4*o.n t^2+o.e t+o.φ t := by
    linarith only [o.constraint ht]
  have he := congrArg (fun x : ℝ => x^2) hs
  have hh := sq_nonneg (o.e t-o.φ t)
  unfold Orbit.e at he hh
  linarith only [he,hz,hh,sq_nonneg (o.n t*o.p t),sq_nonneg (o.n t*o.j t)]

theorem twist_wave (ht : o.a ≤ t) : o.φ t*(o.j t^2+o.p t^2) ≤ 4*(o.n t*o.h t)^2 := by
  have := o.φpos ht
  simpa only [zero_pow (by decide : 2 ≠ 0),add_zero] using
    coupled (z := 0) ht (by rw [zero_pow (by decide : 2 ≠ 0)]; positivity)

private theorem combined {d w v f A B ρ : ℝ} (hw : 0 < w) (he : w^2 = ρ^2+v)
    (hv : 0 < v) (ha : d^2 ≤ v*A) (hb : f^2 ≤ B) :
    |(-d/w)-f*(ρ/w)| ≤ √(A+B) := by
  have hp : 0 ≤ A := nonneg_of_mul_nonneg_right ((sq_nonneg d).trans ha) hv
  have hq := (sq_nonneg f).trans hb
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hw,div_le_iff₀ hw,
    ← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,sq_sqrt (by positivity),he]
  apply le_of_mul_le_mul_left _ hv
  linarith only [sq_nonneg (ρ*d-v*f),mul_le_mul_of_nonneg_left ha
    (show 0 ≤ ρ^2+v by positivity),mul_le_mul_of_nonneg_left hb
    (show 0 ≤ v*(ρ^2+v) by positivity)]

def gain (m : ℝ) := √(1+4*m^2)

theorem impulse (ht : o.a ≤ t) (a : Mark) (x ρ : ℝ) {z : ℝ}
    (hz : z^2 ≤ o.n t^2*(4*o.n t^2+2*o.φ t)) :
    |(back o t).force a x ρ - a.m*z*sin x*(ρ/(back o t).W a x ρ)| ≤ gain a.m*(o.n t*o.h t) := by
  have hb := back_good ht
  have hq : (a.m*z*sin x)^2 ≤ a.m^2*z^2 := by
    rw [mul_pow,mul_pow]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith only [sin_sq_add_cos_sq x,sq_nonneg (cos x)])
  refine (combined (W_pos a x ρ hb) (W_sq a x ρ hb) (mass_pos a x hb)
    (slope_sq a x hb) hq).trans ?_
  change √((1/4+a.m^2)*o.φ t*(o.j t^2+o.p t^2)+a.m^2*z^2) ≤ _
  have hn := o.npos ht
  have hh := o.hpos ht
  unfold gain
  rw [← Real.sqrt_sq (show 0 ≤ o.n t*o.h t by positivity),← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by
    linarith only [twist_wave ht,mul_le_mul_of_nonneg_left (coupled ht hz) (sq_nonneg a.m)])

end
end Tidal.Scattering
