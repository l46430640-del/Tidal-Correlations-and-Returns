import Tidal.Return.Flow

open Set Filter Topology Real
namespace Tidal.Turn.Orbit
noncomputable section
variable (o : Orbit) {t u : ℝ}

/-! A virial estimate with the initial energy as the only normalization.
The same elementary bound on s sinh(s) cosh(s) gives the reverse
inequality needed to prove unbounded amplitude. -/

theorem radial_force (x : ℝ) :
    sinh x^2 ≤ x*sinh x*cosh x ∧ x*sinh x*cosh x ≤ (1+|x|)*sinh x^2 := by
  suffices h : ∀ y : ℝ, 0 ≤ y → sinh y^2 ≤ y*sinh y*cosh y ∧
      y*sinh y*cosh y ≤ (1+y)*sinh y^2 by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact h x hx
    · rw [abs_of_nonpos hx]
      simpa [sinh_neg,cosh_neg] using h (-x) (neg_nonneg.mpr hx)
  intro y hy
  have hh : sinh y ≤ y*cosh y := by
    have hm : MonotoneOn (fun z => z*cosh z - sinh z) (Icc 0 y) := by
      apply increasing
      intro z hz
      refine ⟨_, ((hasDerivAt_id' z).mul (hasDerivAt_cosh z)).sub (hasDerivAt_sinh z), ?_⟩
      linarith [mul_nonneg hz.1 (sinh_nonneg_iff.mpr hz.1)]
    have hc : 0*cosh 0 - sinh 0 ≤ y*cosh y - sinh y :=
      hm (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
    rw [sinh_zero] at hc
    linarith
  have hl : y*cosh y ≤ (1+y)*sinh y := by
    have he := exp_le_one_iff.mpr (neg_nonpos.mpr hy)
    rw [← cosh_sub_sinh] at he
    linarith [mul_le_mul_of_nonneg_left he hy, self_le_sinh_iff.mpr hy]
  have hs := sinh_nonneg_iff.mpr hy
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hh hs,
    mul_le_mul_of_nonneg_right hl hs]

def shift := log (o.R o.a+2*o.h o.a)+2
def age (t : ℝ) := o.T t + o.shift
def ell (t : ℝ) := (log (4*o.h o.a) + log (o.n t) - log (o.φ t))/2
def V (t : ℝ) := o.age t*o.h t - o.s t*o.p t/2 + o.n t*(o.ell t+1/2)

theorem age_le (ht : o.a ≤ t) : |o.s t|+2 ≤ o.age t := by
  have he : exp |o.s t| * o.R t ≤ o.R o.a + 2*o.h o.a := by
    have hx : exp |o.s t| ≤ 1 + 2*sinh |o.s t| := by
      rw [← cosh_add_sinh]
      linarith [cosh_sub_sinh |o.s t|, exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (o.s t)))]
    have h := o.j_lt ht
    rw [j, abs_mul, abs_of_pos (o.rpos ht), abs_sinh] at h
    linarith only [mul_le_mul_of_nonneg_right hx (o.rpos ht).le,
      h, o.h_le le_rfl ht, o.R_le le_rfl ht]
  have hl := log_le_log (mul_pos (exp_pos _) (o.rpos ht)) he
  rw [log_mul (exp_pos _).ne' (o.rpos ht).ne',log_exp] at hl
  unfold age T shift
  linarith

theorem ell_nonneg (ht : o.a ≤ t) : 0 ≤ o.ell t := by
  have he : o.φ t ≤ 4*o.h o.a*o.n t := by
    have hc := o.constraint ht
    unfold e at hc
    linarith only [hc, sq_nonneg (o.p t), sq_nonneg (o.j t), sq_nonneg (o.n t),
      mul_le_mul_of_nonneg_left (o.h_le le_rfl ht) (o.npos ht).le]
  have hl := log_le_log (o.φpos ht) he
  rw [log_mul (mul_pos (by norm_num) (o.hpos le_rfl)).ne' (o.npos ht).ne'] at hl
  unfold ell
  linarith

theorem dell (ht : o.a ≤ t) :
    HasDerivAt o.ell (-o.φ t/(4*o.n t)-2*o.n t+o.h t) t := by
  have q := o.flow t ht
  have hn := q.lapse
  have hf := q.twist
  convert (((q.hn.log hn.ne').const_add (log (4*o.h o.a))).sub
    (q.hφ.log hf.ne')).div_const 2 using 1
  all_goals first | rfl | (unfold h; field_simp; ring)

theorem dV (ht : o.a ≤ t) :
    HasDerivAt o.V (-((o.age t-1)*o.j t^2 -
      o.R t^2*(o.s t*sinh (o.s t)*cosh (o.s t))+o.ell t*o.φ t)/2) t := by
  have q := o.flow t ht
  have hn := q.lapse
  have hage : HasDerivAt o.age (o.n t) t := (o.dT ht).add_const _
  convert ((hage.mul (o.dh ht)).sub ((q.hs.mul q.hp).div_const 2)).add
    (q.hn.mul ((o.dell ht).add_const (1/2))) using 1
  all_goals first | rfl | skip
  have he := o.constraint ht
  unfold e j at he
  simp only [j]
  rw [show -o.φ t/(4*o.n t)-2*o.n t+o.h t =
    -o.φ t/(4*o.n t)+(-2*o.n t+o.h t) by ring, mul_add (o.n t) (-o.φ t/(4*o.n t)),
    show o.n t*(-o.φ t/(4*o.n t)) = -o.φ t/4 by field_simp]
  linarith only [he]

theorem V_le (ht : o.a ≤ t) (hu : t ≤ u) : o.V u ≤ o.V t := by
  apply decreases hu
  intro x hx
  have ha := ht.trans hx.1
  refine ⟨_, o.dV ha, ?_⟩
  have hb : o.s x*sinh (o.s x)*cosh (o.s x) ≤ (o.age x-1)*sinh (o.s x)^2 :=
    (radial_force _).2.trans (mul_le_mul_of_nonneg_right (by linarith [o.age_le ha]) (sq_nonneg _))
  unfold j
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (o.R x)),
    mul_nonneg (o.ell_nonneg ha) (o.φpos ha).le]

theorem virial (ht : o.a ≤ t) : o.age t * o.h t ≤ 2*o.V o.a := by
  have hl := o.V_le le_rfl ht
  rw [V] at hl
  have hp : o.s t*o.p t ≤ o.age t*o.h t := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (by linarith [o.age_le ht]) (o.p_lt ht).le (abs_nonneg _)
      (by linarith [o.age_le ht, abs_nonneg (o.s t)])
  linarith only [hl, hp, mul_nonneg (o.npos ht).le (o.ell_nonneg ht), o.npos ht]

theorem h_zero : Tendsto o.h atTop (𝓝 0) := by
  have hh : Tendsto o.age atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [o.T_atTop.eventually (eventually_ge_atTop (b-o.shift))] with x hx
    exact sub_le_iff_le_add.mp hx
  refine squeeze_zero' ?_ ?_ (hh.const_div_atTop (2*o.V o.a))
  · filter_upwards [eventually_ge_atTop o.a] with t ht using (o.hpos ht).le
  filter_upwards [eventually_ge_atTop o.a] with t ht
  rw [le_div_iff₀ (by linarith [o.age_le ht, abs_nonneg (o.s t)]), mul_comm]
  exact o.virial ht

end
end Tidal.Turn.Orbit
