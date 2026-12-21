import Tidal.MotionPeak.Speed
import Tidal.Duration.Uniform
import Tidal.Transits.Optical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

variable {x y β : ℝ}

def allowance (C x : ℝ) := 16*(1+|C|)*x*log x^3*exp (-x)

theorem size (h : Tail o C) (ht : o.a ≤ t) : 8 ≤ o.T t := by
  by_contra! hl
  have hx := exp_lt_exp.mpr (show (2-3/2)*o.T t < 4 by linarith)
  have he : exp (4:ℝ) ≤ 4^4 := by
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,exp_nat_mul]
    gcongr
    simpa using (exp_le_exp.mpr Flux.log_four.1).trans_eq (exp_log (by norm_num : (0:ℝ)<4))
  linarith only [hx,he,one_le_pow₀ (one_le_two.trans (h.large _ ht).1) (n := 8),
    (h.large _ ht).2.2.2.1]

theorem bound (C : ℝ) (hb : β < 1) :
    ∀ᶠ x in atTop, allowance C x ≤ exp (-(β*x)) := by
  filter_upwards [eventually_gt_atTop 1,dominates (sub_pos.mpr hb) 4 (16*(1+|C|))]
    with x hx he
  rw [allowance,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),← exp_add,
    show -(β*x)+x = (1-β)*x by ring]
  have hl : log x ≤ x := (log_le_sub_one_of_pos (zero_lt_one.trans hx)).trans (by linarith)
  have hp := log_pos hx
  apply le_trans _ he.le
  rw [pow_succ' _ 3,← mul_assoc]
  gcongr

theorem small (C : ℝ) : Tendsto (allowance C) atTop (𝓝 0) := by
  have hl := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<1/2)))
  exact squeeze_zero' ((eventually_gt_atTop 1).mono fun x hx => by
    unfold allowance
    have := log_pos hx
    positivity) (bound C (by norm_num : (1:ℝ)/2 < 1)) hl

theorem charge (h : Tail o C) (ht : o.a ≤ t) :
    ∃ d, HasDerivAt (fun u => allowance C (o.T u)) d t ∧ o.R t ≤ -d := by
  have hx := size h ht
  have hl := Duration.log_ge_one h ht
  have hu := zero_lt_one.trans_le hl
  have hv := zero_lt_two.trans_le (h.large _ ht).1
  have hd := o.dT ht
  have hp := (h.rough _ ht).density
  rw [Flux.chart_n ht] at hp
  change 1/(8*o.T t*log (o.T t)^3) ≤ (1+|C|)*o.n t at hp
  rw [div_le_iff₀ (by positivity)] at hp
  have hy := (hd.mul ((hd.log hv.ne').pow 3)).mul hd.neg.exp
  refine ⟨16*(1+|C|)*o.n t*o.R t*(log (o.T t)^3+3*log (o.T t)^2-o.T t*log (o.T t)^3),?_,?_⟩
  · convert! hy.const_mul (16*(1+|C|)) using 1
    · ext x
      simp only [allowance,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
      ring
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,o.area_eq ht]
    push_cast
    field_simp
    ring
  have hs : 3*log (o.T t)^2 ≤ 3*log (o.T t)^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2 ≤ 3)) (by norm_num)
  have he := mul_le_mul_of_nonneg_right hx (pow_nonneg hu.le 3)
  have hh := o.npos ht
  have h1 := mul_le_mul_of_nonneg_right
    (show 2*(log (o.T t)^3+3*log (o.T t)^2) ≤ o.T t*log (o.T t)^3 by linarith only [hs,he])
    (show 0 ≤ 8*(1+|C|)*o.n t*o.R t by have := o.rpos ht; positivity)
  have hn := mul_le_mul_of_nonneg_right hp (o.rpos ht).le
  linarith only [h1,hn]

end
end Tidal.MotionPeak
