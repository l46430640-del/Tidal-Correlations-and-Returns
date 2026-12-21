import Tidal.Still.Drag
import Tidal.Uniqueness.Polar

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
theorem polar_deriv (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0)
    (hz : sin z = 0) (ht : 0 ≤ t) :
    let s := o.s t
    let x := p t 0
    let u := vertical o p t
    HasDerivAt (polarError o p z)
      (o.R t*((1-cos z*tanh s)/red s x u)*(sin (x-z)*u)-2*growth o t*u^2) t := by
  intro s x u
  have hi := flow hp hm hk ht
  have he : sin x = sin (x-z)*cos z := by
    simpa [hz] using sin_add (x-z) z
  have hd : HasDerivAt (polarError o p z)
      (o.R t*((1-cos z*tanh s)/red s x u)*(sin (x-z)*u)-2*growth o t*u^2) t := by
    convert! (((hi.1.sub_const z).cos.const_sub 1).add (hi.2.2.pow 2)) using 1
    simp only [push]
    change _ = -(-sin (x-z)*(o.R t*(u/red s x u)))+
      2*u^(2-1)*(-o.R t*(sin x*tanh s/2/red s x u)-growth o t*u)
    rw [he]
    ring
  exact hd

theorem chord (s x u z R : ℝ) (hz : sin z = 0) (hx : 0 ≤ cos (x-z))
    (hr : 0 < R) :
    -(2*R*|sin (x-z)*u|) ≤ R*((1-cos z*tanh s)/red s x u)*(sin (x-z)*u) := by
  have he : |(1-cos z*tanh s)/red s x u| ≤ 2 := by
    rw [abs_div,abs_of_pos (red_pos ..),div_le_iff₀ (red_pos ..)]
    exact chord_factor s x u z hz hx
  apply le_trans _ (neg_abs_le _)
  conv_rhs => rw [abs_mul,abs_mul,abs_of_pos hr]
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (abs_nonneg (sin (x-z)*u))) hr.le]

theorem polar (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0)
    (hz : sin z = 0) (ht : 0 ≤ t) (hx : 0 ≤ cos (p t 0-z)) (hl : width o t ≤ 1) :
    ∃ v, HasDerivAt (polarError o p z) v t ∧
      -(gain o t + 2*cost o t)*polarError o p z t ≤ v := by
  have hw := hp.zero.le.trans ht
  let s := o.s t
  let x := p t 0
  let u := vertical o p t
  refine ⟨_,polar_deriv hp hm hk hz ht,?_⟩
  have hm' : sin (x-z)^2+u^2 ≤ 2*loss (x-z) u := by
    unfold loss
    linarith only [sin_sq_add_cos_sq (x-z),sq_nonneg (1-cos (x-z)),sq_nonneg u]
  change -(gain o t+2*cost o t)*loss (x-z) u ≤
    o.R t*((1-cos z*tanh s)/red s x u)*(sin (x-z)*u)-2*growth o t*u^2
  linarith only [chord s x u z (o.R t) hz hx (o.rpos hw),
    mixed hw hl (sin (x-z)) u,mul_le_mul_of_nonneg_right (drag hw) (sq_nonneg u),
    mul_le_mul_of_nonneg_left hm' (cost_pos hw).le,
    mul_le_mul_of_nonneg_left (loss_bounds (x-z) u).1 (gain_nonneg hw)]

end
end Tidal.Still
