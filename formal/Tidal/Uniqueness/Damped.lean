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

theorem vertical_small (h : Tail o C) (hp : Flight o a p) (hp' : Arrives o a p q)
    (hm : a.m = 0) (hk : a.k = 0) (hz : q 1 = 0) (ht : 0 ≤ t) :
    |vertical o p t| ≤ 2*budget o t := by
  let g (s : ℝ) := 2*budget o s*scale o s
  have he (s : ℝ) (hs : t ≤ s) : |p t 1-p s 1| ≤ g t-g s := by
    apply variation (f := fun s => p s 1) hs
    intro u hu
    have hv := ht.trans hu.1
    have hx := hp.zero.le.trans hv
    have ha := scale_pos hx
    have hr := o.rpos hx
    have hf := exp_pos (-(o.T u/2))
    refine ⟨_,_,(flow hp hm hk hv).2.1,
      ((dbudget hx).const_mul 2).mul (dscale hx),?_⟩
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos ha,abs_of_pos hr]
    refine (mul_le_of_le_one_right (mul_pos hr ha).le (push_le ..)).trans ?_
    unfold budget reach
    linarith only [mul_le_mul_of_nonneg_right (h.speed hx) ha.le,
      mul_le_mul_of_nonneg_right (growth_le hx) (mul_pos hf ha).le]
  have hg : Tendsto g atTop (𝓝 0) := by
    have hu := ((vanishes_budget o).const_mul 2).mul_const 2
    rw [mul_zero,zero_mul] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · exact (eventually_ge_atTop o.a).mono fun _ hs =>
        (mul_pos (mul_pos two_pos (reach_pos _)) (scale_pos hs)).le
    exact (eventually_ge_atTop o.a).mono fun _ hs =>
      mul_le_mul_of_nonneg_left (scale_le h hs) (mul_pos two_pos (reach_pos _)).le
  have h1 := le_of_tendsto_of_tendsto
    (((tendsto_pi_nhds.mp hp'.tends 1).const_sub (p t 1)).abs) (hg.const_sub (g t))
    ((eventually_ge_atTop t).mono he)
  rw [hz,sub_zero,sub_zero] at h1
  rw [vertical,abs_div,abs_of_pos (scale_pos (hp.zero.le.trans ht)),
    div_le_iff₀ (scale_pos (hp.zero.le.trans ht))]
  exact h1

end
end Tidal.Uniqueness
