import Tidal.Uniqueness.Momentum

open Set Filter Topology Real
namespace Tidal.Uniqueness
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

/-! With zero Killing momenta the scale of the transverse momentum
can itself be exponentially small. Use the same scale at every angle. -/

variable {o : Orbit} {C t : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

def scale (o : Orbit) (t : ℝ) := o.R t*√(o.φ t)*√(cosh (o.s t))
def growth (o : Orbit) (t : ℝ) := o.n t-o.h t+o.p t/2*tanh (o.s t)

theorem scale_pos (ht : o.a ≤ t) : 0 < scale o t :=
  mul_pos (mul_pos (o.rpos ht) (sqrt_pos.mpr (o.φpos ht))) (sqrt_pos.mpr (cosh_pos _))

theorem dscale (ht : o.a ≤ t) : HasDerivAt (scale o) (growth o t*scale o t) t := by
  have h1 := cosh_pos (o.s t)
  have h2 := sqrt_pos.mpr h1
  convert! (((o.flow _ ht).hR.mul (twist_deriv ht)).mul
    ((o.flow _ ht).hs.cosh.sqrt h1.ne')) using 1
  simp only [growth,scale,Pi.mul_apply,tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination
    o.R t * √(o.φ t) * o.p t * sinh (o.s t) * sq_sqrt h1.le

theorem abs_tanh (s : ℝ) : |tanh s| < 1 := by
  rw [tanh_eq_sinh_div_cosh,abs_div,abs_of_pos (cosh_pos s),div_lt_one (cosh_pos s)]
  apply lt_of_pow_lt_pow_left₀ 2 (cosh_pos s).le
  rw [sq_abs]
  linarith [cosh_sq_sub_sinh_sq s]

theorem growth_le (ht : o.a ≤ t) : growth o t ≤ o.n t/4 := by
  have he := o.constraint ht
  unfold Orbit.e at he
  have ht' := (abs_tanh (o.s t)).le
  have hl := le_abs_self (o.p t*tanh (o.s t))
  rw [abs_mul] at hl
  apply le_of_mul_le_mul_left _ (o.npos ht)
  unfold growth
  linarith only [he,sq_nonneg (o.j t),o.φpos ht,sq_abs (o.p t),sq_nonneg (|o.p t|-o.n t),
    mul_le_mul_of_nonneg_left (hl.trans (mul_le_of_le_one_right (abs_nonneg _) ht'))
      (o.npos ht).le]

theorem scale_le (h : Tail o C) (ht : o.a ≤ t) : scale o t ≤ 2 := by
  have hc : o.R t*cosh (o.s t) ≤ 2 :=
    (C_upper ht).trans (by linarith only [R_le_one h ht,h.energy _ ht])
  have hr := o.rpos ht
  have hb := cosh_pos (o.s t)
  have hp := o.φpos ht
  have hz : o.φ t ≤ 1 := by simpa using (sqrt_le_iff.mp ((phi_le ht).trans (h.energy _ ht))).2
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
  rw [scale,mul_pow,mul_pow,sq_sqrt hp.le,sq_sqrt hb.le]
  have hh := mul_le_of_le_one_right (mul_pos hr hb).le hz
  linarith only [mul_le_of_le_one_left (show 0 ≤ o.R t*cosh (o.s t)*o.φ t by positivity)
    (R_le_one h ht),hh,hc]

def red (s x u : ℝ) := √(u^2+1-cos x*tanh s)

theorem delta_pos (s x : ℝ) : 0 < 1-cos x*tanh s := by
  have ht := abs_tanh s
  apply sub_pos.mpr
  apply (le_abs_self _).trans_lt
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans_lt ht

theorem red_pos (s x u : ℝ) : 0 < red s x u :=
  sqrt_pos.mpr (by linarith [delta_pos s x,sq_nonneg u])

theorem red_sq (s x u : ℝ) : red s x u^2 = u^2+1-cos x*tanh s :=
  sq_sqrt (by linarith [delta_pos s x,sq_nonneg u])

theorem red_u (s x u : ℝ) : |u| ≤ red s x u := by
  rw [← sq_le_sq₀ (abs_nonneg _) (red_pos s x u).le,sq_abs,red_sq]
  linarith [delta_pos s x]

theorem red_x (s x u : ℝ) : |sin x*tanh s| ≤ 2*red s x u := by
  have ht := (abs_tanh s).le
  have hp := red_pos s x u
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow 2,red_sq]
  have he := sq_le_sq₀ (abs_nonneg _) zero_le_one |>.mpr ht
  rw [sq_abs] at he
  linarith only [he,congrArg (fun w => w*tanh s^2) (sin_sq_add_cos_sq x),
    sq_nonneg (1-cos x*tanh s),sq_nonneg u,delta_pos s x]

theorem inverse (s x u : ℝ) : 1 ≤ 2*cosh s*red s x u := by
  have he : 1 ≤ 2*cosh s*cone s x := by
    have hh := cone_pos s x
    have hg : |sinh s| ≤ cosh s := by
      rw [← sq_le_sq₀ (abs_nonneg _) (cosh_pos s).le,sq_abs]; linarith [cosh_sq_sub_sinh_sq s]
    rw [← div_le_iff₀ hh,cone_inverse]
    have hl := neg_le_abs (tilt s x*sinh s)
    rw [abs_mul] at hl
    linarith only [hg,hl,mul_le_of_le_one_left (abs_nonneg (sinh s)) (tilt_le s x)]
  have hh := cosh_pos s
  have hp := red_pos s x u
  rw [← sq_le_sq₀ zero_le_one (by positivity),mul_pow,red_sq,tanh_eq_sinh_div_cosh]
  field_simp
  unfold cone at he
  nlinarith only [he,sq_nonneg (cosh s*u)]

end
end Tidal.Uniqueness
