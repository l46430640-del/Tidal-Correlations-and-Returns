import Tidal.Mild.Vertical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mild
noncomputable section
open scoped NNReal

open Real Turn
open scoped Classical
variable {o : Orbit} {t u ε x κ : ℝ}

open Particle Particle.Sky Liouville Uniqueness
variable {a : Mark} {p r : ℝ → Plane} {q : Plane} {C : ℝ}

theorem radial_lower (s x v : ℝ) : 1 ≤ 2*cosh s*red s x v := by
  have hh := cosh_pos s
  have ht : cos x*tanh s ≤ |tanh s| := (le_abs_self (cos x*tanh s)).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
  have ha := abs_tanh s
  have he : (1-tanh s^2)*cosh s^2 = 1 := by
    rw [tanh_eq_sinh_div_cosh,div_pow,sub_mul,one_mul,div_mul_cancel₀ _ (sq_pos_of_pos hh).ne']
    exact cosh_sq_sub_sinh_sq _
  have hl : 1-tanh s^2 ≤ 4*red s x v^2 := by
    rw [red_sq]
    linarith only [sq_nonneg (1-|tanh s|),sq_abs (tanh s),ha,sq_nonneg v,ht]
  rw [← sq_le_sq₀ zero_le_one (mul_pos (by positivity) (red_pos _ _ _)).le]
  linarith only [he,mul_le_mul_of_nonneg_right hl (sq_nonneg (cosh s))]

theorem wave_bound (ht : o.a ≤ t) (hr : o.R t ≤ o.n t) :
    (o.R t*cosh (o.s t))^2 ≤ 4*o.n t*o.h t := by
  have he := o.constraint ht
  unfold Orbit.e Orbit.j at he
  rw [mul_pow,cosh_sq]
  linarith only [he,pow_le_pow_left₀ (o.rpos ht).le hr 2,
    sq_nonneg (o.p t),o.φpos ht,sq_nonneg (o.n t)]

theorem velocity_bound {v : ℝ} (ht : o.a ≤ t)
    (hv : |v| ≤ 4*(o.R t/o.h t)) (x : ℝ) :
    |o.R t * (v/red (o.s t) x v)| ≤ 8*(o.R t/o.h t)*(o.R t*cosh (o.s t)) := by
  have hs := o.rpos ht
  have hh := o.hpos ht
  have he := red_pos (o.s t) x v
  rw [abs_mul,abs_of_pos hs,abs_div,abs_of_pos he,← mul_div_assoc,div_le_iff₀ he]
  linarith only [mul_le_mul_of_nonneg_left hv hs.le,
    mul_le_mul_of_nonneg_left (radial_lower (o.s t) x v)
      (show 0 ≤ o.R t*(o.R t/o.h t) by positivity)]

theorem speed_sq {v : ℝ} (ht : o.a ≤ t) (hr : o.R t ≤ o.n t)
    (hv : |v| ≤ 4*(o.R t/o.h t)) (x : ℝ) :
    (o.R t * (v / red (o.s t) x v))^2 ≤ 256*(o.R t/o.h t)*o.n t^2 := by
  have hh := o.hpos ht
  have hs := o.rpos ht
  have hn := o.npos ht
  have hc := cosh_pos (o.s t)
  have hi := velocity_bound ht hv x
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) hi 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (wave_bound ht hr) (sq_nonneg _)).trans
  field_simp
  linarith only [hr]

end
end Tidal.Mild
