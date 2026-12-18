import Tidal.Uniqueness.Weight

open Set Filter Topology Real
namespace Tidal.Uniqueness
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

variable {o : Orbit} {C t : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

theorem terminal (h : Tail o C) (hp : Flight o a p) (hr : Flight o a r)
    (hp' : Arrives o a p q) (hr' : Arrives o a r q)
    (hm : a.m = 0) (hk : a.k = 0) (hz : q 1 = 0) :
    Tendsto (fun t => exp (amplifier o C t)*gap (fun s => p s 0-r s 0)
      (fun s => vertical o p s-vertical o r s) t) atTop (𝓝 0) := by
  have hd := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (o.T_atTop.atTop_div_const (show (0:ℝ)<8 by norm_num)))
  have hb := hd.const_mul 80
  rw [mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun t => mul_nonneg (exp_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))) ?_
  filter_upwards [amp_upper h,eventually_ge_atTop 0] with s hs hs'
  have hh : 0 < budget o s := reach_pos _
  have hx : |p s 0-r s 0| ≤ 2*budget o s := by
    linarith only [abs_sub_le (p s 0) (q 0) (r s 0),hp'.angle s hs',hr'.angle s hs',
      abs_sub_comm (q 0) (r s 0)]
  have hy : |vertical o p s-vertical o r s| ≤ 4*budget o s := by
    linarith only [abs_sub (vertical o p s) (vertical o r s),vertical_small h hp hp' hm hk hz hs',
      vertical_small h hr hr' hm hk hz hs']
  have he : gap (fun s => p s 0-r s 0) (fun s => vertical o p s-vertical o r s) s ≤
      20*budget o s^2 := by
    unfold gap
    linarith only [sq_le_sq.mpr (hx.trans (le_abs_self _)),sq_le_sq.mpr (hy.trans (le_abs_self _))]
  refine (mul_le_mul (exp_le_exp.mpr hs) he (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (exp_pos _).le).trans_eq ?_
  change _ = 80*exp (-(o.T s/8))
  rw [budget,reach,show -(o.T s/8) = 7/8*o.T s + (-(o.T s/2)+ -(o.T s/2)) by ring,
    exp_add,exp_add]
  ring

theorem rest_unique (h : Tail o C) (hp : Flight o a p) (hr : Flight o a r)
    (hp' : Arrives o a p q) (hr' : Arrives o a r q)
    (hm : a.m = 0) (hk : a.k = 0) (hz : q 1 = 0) : p 0 = r 0 := by
  have hd := terminal h hp hr hp' hr' hm hk hz
  apply same hp hr
  have he : ∀ᶠ t in atTop, p t 0-r t 0 = 0 ∧ vertical o p t-vertical o r t = 0 := by
    refine backward ?_ hd
    filter_upwards [amp_lower h,eventually_ge_atTop 0] with t hh ht
    obtain ⟨W,hw,hW⟩ := hh
    have hx := hp.zero.le.trans ht
    have hc := C_pos (back_good hx)
    have hg := growth_le hx
    have hn := o.npos hx
    have hy := flow hp hm hk ht
    have hz' := flow hr hm hk ht
    let s := o.s t
    let u := vertical o p t
    let v := vertical o r t
    refine ⟨_,-o.R t*(push s (p t 0) u-push s (r t 0) v),growth o t,4*(back o t).C,_,
      hy.1.sub hz'.1,?_,hw,?_,?_,by positivity,by linarith,by linarith⟩
    · convert! hy.2.2.sub hz'.2.2 using 1
      ring
    · rw [← mul_sub,abs_mul,abs_of_pos (o.rpos hx)]
      have hl := quotient s (p t 0) (r t 0) u v (speed_le s (r t 0) v)
        (le_add_of_nonneg_left (abs_nonneg _))
      simp only [Sky.C,back]
      linarith only [mul_le_mul_of_nonneg_left hl (o.rpos hx).le]
    rw [abs_mul,abs_neg,abs_of_pos (o.rpos hx)]
    simp only [Sky.C,back]
    linarith only [mul_le_mul_of_nonneg_left (push_change s (p t 0) (r t 0) u v) (o.rpos hx).le]
  apply Eventually.frequently
  filter_upwards [he,eventually_ge_atTop o.a] with t ht ht'
  exact ⟨ht.1,sub_eq_zero.mpr ((div_left_inj' (scale_pos ht').ne').mp (sub_eq_zero.mp ht.2))⟩

theorem unique (h : Tail o C) (hp : Flight o a p) (hr : Flight o a r)
    (hp' : Arrives o a p q) (hr' : Arrives o a r q) : p 0 = r 0 := by
  by_cases ha : a.m ≠ 0 ∨ a.k ≠ 0 ∨ q 1 ≠ 0
  · exact away_unique h hp hr hp' hr' (polynomial h hp hp' ha)
  push Not at ha
  exact rest_unique h hp hr hp' hr' ha.1 ha.2.1 ha.2.2

theorem injective (h : Tail o C) (h0 : o.a = 0) (a : Mark) :
    Function.Injective (endpoint o a) := by
  intro p r he
  have hp := arrival h h0 a p
  rw [he] at hp
  simpa using unique h (flies h0 a p) (flies h0 a r) hp (arrival h h0 a r)

end
end Tidal.Uniqueness
