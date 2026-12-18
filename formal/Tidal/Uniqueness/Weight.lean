import Tidal.Uniqueness.Damped

open Set Filter Topology Real
namespace Tidal.Uniqueness
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

/-! A local primitive dominates the possible polar amplification.
Only the equations for H and area, and the two rough bounds, enter. -/

variable {o : Orbit} {C t : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

def amplifier (o : Orbit) (C t : ℝ) :=
  3/4*o.T t+8192*(1+|C|)*(4*C*log (o.T t)^4-o.h t*o.T t*log (o.T t)^3)

theorem amp_upper (h : Tail o C) : ∀ᶠ t in atTop, amplifier o C t ≤ 7/8*o.T t := by
  filter_upwards [eventually_ge_atTop o.a,(tendsto_log_atTop.comp o.T_atTop).eventually
    (Shadow.dominates (by norm_num : (0:ℝ)<1) 4 (8*8192*(1+|C|)*4*C))] with t ht hu
  have hh := zero_lt_one.trans_le (one_le_two.trans (h.large _ ht).1)
  have hl := zero_lt_one.trans_le (Duration.log_ge_one h ht)
  simp only [Function.comp_apply,one_mul,exp_log hh] at hu
  unfold amplifier
  linarith only [hu,mul_pos (show 0 < 1+|C| by positivity)
    (mul_pos (mul_pos (o.hpos ht) hh) (pow_pos hl 3))]

theorem amp_lower (h : Tail o C) : ∀ᶠ t in atTop, ∃ W, HasDerivAt (amplifier o C) W t ∧
    o.n t/2+16*(back o t).C ≤ W := by
  filter_upwards [eventually_ge_atTop o.a,negligible h 128 0] with t ht he
  have hh := zero_lt_one.trans_le (one_le_two.trans (h.large _ ht).1)
  have hn := o.npos ht
  have hl := Duration.log_ge_one h ht
  have hh' := o.hpos ht
  have he' := exp_le_one_iff.mpr (by linarith : -(o.T t/2) ≤ 0)
  rw [pow_zero,mul_one] at he
  have hr : 128*o.R t ≤ o.n t := he.trans (mul_le_of_le_one_right hn.le he')
  have ha := (h.rough _ ht).density
  change 1/(8*o.T t*log (o.T t)^3) ≤ (1+|C|)*State.n (State.chart o t) at ha
  rw [Flux.chart_n ht,div_le_iff₀ (by positivity)] at ha
  have hb := (h.rough _ ht).energy
  rw [Flux.chart_h ht] at hb
  change o.h t ≤ 4*C/o.T t at hb
  rw [le_div_iff₀ hh] at hb
  have hc : (back o t).C ≤ o.R t+|o.j t| := by
    have rh := o.rpos ht
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [C_eq]
    change o.R t^2+o.j t^2 ≤ _
    nlinarith only [sq_abs (o.j t),mul_nonneg rh.le (abs_nonneg (o.j t))]
  have hj : 16*|o.j t| ≤ o.n t/8+4096*(1+|C|)*o.j t^2*o.T t*log (o.T t)^3 := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (o.j t)),
      sq_nonneg (o.n t-64*|o.j t|),sq_abs (o.j t)]
  have hd := (o.dT ht).log hh.ne'
  refine ⟨_,((o.dT ht).const_mul (3/4)).add ((((hd.pow 4).const_mul (4*C)).sub
    (((o.dh ht).mul (o.dT ht)).mul (hd.pow 3))).const_mul (8192*(1+|C|))),?_⟩
  norm_num
  have hu : o.h t*o.n t*log (o.T t)^3+
      o.h t*o.T t*(3*log (o.T t)^2*(o.n t/o.T t)) ≤
      4*C*(4*log (o.T t)^3*(o.n t/o.T t)) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl (mul_pos hh' hh).le,
      mul_le_mul_of_nonneg_right hb (zero_le_one.trans hl)]
  linarith only [hr,hc,hj,mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+|C| by positivity)]

end
end Tidal.Uniqueness
