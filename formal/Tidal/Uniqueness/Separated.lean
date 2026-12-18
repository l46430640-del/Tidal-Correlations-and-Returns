import Tidal.Uniqueness.Compact

open Set Filter Topology Real
namespace Tidal.Uniqueness
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

variable {o : Orbit} {C t : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

theorem ratio {x y w j P A B : ℝ} (hw : 0 < w) (hj : 0 < j) (hh : 1 ≤ P*w)
    (hp : 1 ≤ P) (hb : 1 ≤ B) (hy : |y/j| ≤ B) (hd : |x-y| ≤ A)
    (he : |w^2-j^2| ≤ A) : |x/w-y/j| ≤ 2*B*P^2*A := by
  have ha := (abs_nonneg _).trans hd
  have hp' := zero_le_one.trans hp
  have hb' := zero_le_one.trans hb
  have h1 : |w-j| ≤ P*A := by
    rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos hw hj)] at he
    linarith only [mul_le_mul_of_nonneg_left he hp',mul_le_mul_of_nonneg_left hh (abs_nonneg (w-j)),
      mul_nonneg (abs_nonneg (w-j)) (mul_nonneg hp' hj.le)]
  have h2 : |x/w-y/j| *w ≤ 2*B*P*A := by
    rw [← abs_of_pos hw,← abs_mul,abs_of_pos hw,
      show (x/w-y/j)*w = x-y-y/j*(w-j) by field_simp; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith only [hd,mul_le_mul hy h1 (abs_nonneg _) hb',
      le_mul_of_one_le_left ha (one_le_mul_of_one_le_of_one_le hb hp)]
  linarith only [mul_le_mul_of_nonneg_left h2 hp',
    mul_le_mul_of_nonneg_left hh (abs_nonneg (x/w-y/j))]

def Away (o : Orbit) (a : Mark) (p : ℝ → Plane) :=
  ∃ U ≥ (1:ℝ), ∀ᶠ t in atTop, 1 ≤ U*o.T t^4*packet o a p t

theorem negligible (h : Tail o C) (K : ℝ) (m : ℕ) :
    ∀ᶠ t in atTop, K*o.T t^m*o.R t ≤ o.n t*exp (-(o.T t/2)) := by
  filter_upwards [eventually_ge_atTop o.a,
    o.T_atTop.eventually (Shadow.dominates (show 0 < (1:ℝ)/2 by norm_num) (m+2) K)]
    with t ht he
  have h1 := h.coarse _ ht
  have hn := o.npos ht
  have hp : 0 < o.T t := zero_lt_one.trans_le (one_le_two.trans (h.large _ ht).1)
  rw [← o.area_eq ht,exp_neg,exp_neg,
    show exp (o.T t) = exp (o.T t/2)*exp (o.T t/2) by rw [← exp_add]; congr 1; ring]
  rw [pow_add,show (1:ℝ)/2*o.T t = o.T t/2 by ring] at he
  field_simp
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  linarith only [he,mul_le_mul_of_nonneg_left h1 (exp_pos (o.T t/2)).le]

theorem divided (h : Tail o C) (hp : Arrives o a p q) (hr : Arrives o a r q)
    (ha : Away o a p) :
    ∃ D ≥ (1:ℝ), ∀ᶠ t in atTop,
      let x := p t 0
      let y := r t 0
      let b := o.n t*exp (-(o.T t/2))
      |(back o t).L a x-(back o t).L a y| ≤ D*span (p t) (r t) ∧
      |o.R t*(p t 1/packet o a p t)-o.R t*(r t 1/packet o a r t)| ≤ b*span (p t) (r t) ∧
      |o.R t*(back o t).force a x (p t 1)-o.R t*(back o t).force a y (r t 1)| ≤
        b*span (p t) (r t) := by
  obtain ⟨U,hu,hU⟩ := ha
  obtain ⟨D,hd,hD⟩ := diff h hp hr
  have hm : 1 ≤ M a := by
    unfold Liouville.M
    linarith [abs_nonneg a.m,abs_nonneg a.k,
      mul_nonneg (by positivity : 0 ≤ |a.c|+3) (abs_nonneg a.m)]
  refine ⟨D,hd,?_⟩
  filter_upwards [eventually_ge_atTop o.a,hU,hD,negligible h (2*M a*U^2*D) 8]
    with t ht h1 h2 h3
  have hh := back_good ht
  have hw : 0 < packet o a p t := W_pos _ _ _ hh
  have hj : 0 < packet o a r t := W_pos _ _ _ hh
  have hh' := one_le_mul_of_one_le_of_one_le hu
    (one_le_pow₀ (one_le_two.trans (h.large _ ht).1) (n := 4))
  have hs := span_pos (p t) (r t)
  have rr {x y : ℝ} (hy : |y/packet o a r t| ≤ M a) (he : |x-y| ≤ D*span (p t) (r t)) :
      |o.R t*(x/packet o a p t)-o.R t*(y/packet o a r t)| ≤
        o.n t*exp (-(o.T t/2))*span (p t) (r t) := by
    rw [← mul_sub,abs_mul,abs_of_pos (o.rpos ht)]
    have hx := ratio hw hj h1 hh' hm hy he h2.2.2
    linarith only [mul_le_mul_of_nonneg_left hx (o.rpos ht).le,mul_le_mul_of_nonneg_right h3 hs]
  refine ⟨h2.1,rr ?_ ?_,rr ((force_le a _ _ hh).trans (bounds h ht a).1) ?_⟩
  · rw [abs_div,abs_of_pos hj]
    exact ((div_lt_one hj).mpr (rho_lt a (r t 0) (r t 1) hh)).le.trans hm
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_mul_of_one_le_left hs hd)
  rw [neg_sub_neg,abs_sub_comm]
  exact h2.2.1

theorem away_unique (h : Tail o C) (hp : Flight o a p) (hr : Flight o a r)
    (hp' : Arrives o a p q) (hr' : Arrives o a r q) (ha : Away o a p) :
    p 0 = r 0 := by
  obtain ⟨D,hd,hD⟩ := divided h hp' hr' ha
  let w (t : ℝ) := -4*(budget o t+2*D*o.n t)
  have hw : Tendsto w atTop (𝓝 0) := by
    have he := ((vanishes_budget o).add ((vanishes_n h).const_mul (2*D))).const_mul (-4)
    rw [mul_zero,add_zero,mul_zero] at he
    exact he
  refine same hp hr (backward (w := w) (x := fun t => p t 0-r t 0)
    (y := fun t => p t 1-r t 1) ?_ ?_).frequently
  · filter_upwards [eventually_ge_atTop 0,hD] with t ht hh
    have hx := hp.zero.le.trans ht
    have hz := mul_nonneg (zero_le_one.trans hd) (o.φpos hx).le
    have hn := mul_pos (o.npos hx) (exp_pos (-(o.T t/2)))
    refine ⟨_,(o.R t*(back o t).force a (p t 0) (p t 1)-(back o t).L a (p t 0)*o.φ t)-
      (o.R t*(back o t).force a (r t 0) (r t 1)-(back o t).L a (r t 0)*o.φ t),0,o.n t*exp (-(o.T t/2))+D*o.φ t,_,
      (hp.angular ht).sub (hr.angular ht),?_,
      ((dbudget hx).add (((o.flow _ hx).hn).const_mul (2*D))).const_mul (-4),
      hh.2.1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hz) (span_pos ..)),
      ?_,add_nonneg hn.le hz,by linarith,by linarith⟩
    · rw [zero_mul,sub_zero]
      exact (hp.momentum ht).sub (hr.momentum ht)
    rw [sub_sub_sub_comm,← sub_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (o.φpos hx)]
    change _ ≤ _*span (p t) (r t)
    linarith only [hh.2.2,mul_le_mul_of_nonneg_right hh.1 (o.φpos hx).le]
  have he (i : Fin 2) := (tendsto_pi_nhds.mp hp'.tends i).sub (tendsto_pi_nhds.mp hr'.tends i)
  have hf := ((continuous_exp.tendsto _).comp hw).mul (((he 0).pow 2).add ((he 1).pow 2))
  norm_num at hf
  exact hf

end
end Tidal.Uniqueness
