import Tidal.Uniqueness.Reach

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
  exact Real.abs_tanh_lt_one s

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

end
end Tidal.Uniqueness
