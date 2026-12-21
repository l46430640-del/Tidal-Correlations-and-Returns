import Tidal.Uniqueness.Lipschitz

open Set Filter Topology Real
namespace Tidal.Uniqueness
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

variable {o : Orbit} {C t : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

def vertical (o : Orbit) (p : ℝ → Plane) (t : ℝ) := p t 1/scale o t

theorem split (ht : o.a ≤ t) (hm : a.m = 0) (hk : a.k = 0) (p : ℝ → Plane) :
    packet o a p t = scale o t*red (o.s t) (p t 0) (vertical o p t) := by
  have hs := scale_pos ht
  have hh := cosh_pos (o.s t)
  have hl := red_pos (o.s t) (p t 0) (vertical o p t)
  apply (sq_eq_sq₀ (W_pos _ _ _ (back_good ht)).le (mul_pos hs hl).le).mp
  rw [W_sq _ _ _ (back_good ht),mul_pow,red_sq,vertical]
  rw [show scale o t^2*((p t 1/scale o t)^2+1-cos (p t 0)*tanh (o.s t)) =
    (p t 1)^2+scale o t^2*(1-cos (p t 0)*tanh (o.s t)) by field_simp; ring]
  simp only [scale,mul_pow,sq_sqrt hh.le,sq_sqrt (o.φpos ht).le,
    mass,Sky.F,Sky.L,hm,hk,back,cone,tanh_eq_sinh_div_cosh]
  field_simp
  ring

theorem flow (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0) (ht : 0 ≤ t) :
    let s := o.s t
    let x := p t 0
    let u := vertical o p t
    HasDerivAt (fun y => p y 0) (o.R t*(u/red s x u)) t ∧
    HasDerivAt (fun y => p y 1) (-o.R t*scale o t*push s x u) t ∧
    HasDerivAt (vertical o p) (-o.R t*push s x u-growth o t*u) t := by
  have hx := hp.zero.le.trans ht
  have hs := scale_pos hx
  have hh := cosh_pos (o.s t)
  have hl := red_pos (o.s t) (p t 0) (vertical o p t)
  have he : (back o t).W a (p t 0) (p t 1) = _ := split hx hm hk p
  have hd : HasDerivAt (fun y => p y 1)
      (-o.R t*scale o t*push (o.s t) (p t 0) (vertical o p t)) t := by
    convert! hp.momentum ht using 1
    rw [Sky.force,he,push,tanh_eq_sinh_div_cosh]
    simp only [Sky.slope,Sky.L,hm,hk,back,J]
    field_simp
    simp only [scale,mul_pow,sq_sqrt hh.le,sq_sqrt (o.φpos hx).le]
    ring
  refine ⟨?_,hd,?_⟩
  · convert! hp.angular ht using 1
    rw [he,vertical]
    field_simp
  convert! hd.div (dscale hx) hs.ne' using 1
  simp only [vertical]
  field_simp

theorem red_lower (hp : Tendsto p atTop (𝓝 q)) (hz : sin (q 0) ≠ 0) (o : Orbit) :
    ∃ D > (0:ℝ), ∀ᶠ t in atTop,
      1 ≤ D*red (o.s t) (p t 0) (vertical o p t) := by
  have he : |cos (q 0)| < 1 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    linarith only [sin_sq_add_cos_sq (q 0),sq_pos_of_ne_zero hz]
  obtain ⟨k,hk,hk'⟩ := exists_between he
  have hh := sub_pos.mpr hk'
  refine ⟨1/√(1-k),by positivity,?_⟩
  have hl := (continuous_cos.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hp 0)).abs
  filter_upwards [hl.eventually_le_const hk] with t ht
  have hb : |cos (p t 0)| ≤ k := ht
  have ht' : cos (p t 0)*tanh (o.s t) ≤ k := (le_abs_self (cos (p t 0)*tanh (o.s t))).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_tanh (o.s t)).le).trans hb)
  rw [one_div,le_inv_mul_iff₀ (by positivity),mul_one]
  apply sqrt_le_sqrt
  linarith only [ht',sq_nonneg (vertical o p t)]

end
end Tidal.Uniqueness
