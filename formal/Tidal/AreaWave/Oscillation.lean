import Tidal.AreaWave.Balance

open Set Filter Topology Real
namespace Tidal.AreaWave
noncomputable section
open scoped Classical ContDiff
open Weaver

/-! On a finite time slab the adjusted energy has a uniform bound,
and with it the spatial oscillation of log d. -/

open MeasureTheory

theorem increasing {V : Set ℝ} {g : ℝ → ℝ} (hi : V.OrdConnected)
    (h : ∀ s ∈ V, ∃ y, HasDerivAt g y s ∧ 0 ≤ y) : MonotoneOn g V := by
  choose y hd hy using h
  apply monotoneOn_of_deriv_nonneg (convex_iff_ordConnected.mpr hi)
  · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
  · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
  intro s hs
  rw [(hd s (interior_subset hs)).deriv]
  exact hy s _

theorem changing {g : ℝ → ℝ} {b t : ℝ}
    (h : ∀ s ∈ uIcc 0 t, ∃ y, HasDerivAt g y s ∧ |y| ≤ b) :
    |g t-g 0| ≤ b*|t| := by
  choose! y hd hy using h
  simpa [Real.norm_eq_abs] using
    (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hd s hs).hasDerivWithinAt) hy left_mem_uIcc right_mem_uIcc

variable {f : Row} {U : Set ℝ} {v : Point → Fin 6 → ℝ} {p : Point} {t x R : ℝ}

namespace Slab
variable (h : Slab f U v) (ht : t ∈ U)
include h ht

theorem wave_le : mean (wave v) t ≤ mean (total v) t :=
  mean_compare (integral _ _ fun _ => (h.sm_wave ht).continuousAt)
    (integral _ _ fun _ => (h.sm_total ht).continuousAt) (fun _ => wave_total ..)

theorem drift_le : |mean (drift v) t| ≤ 3*mean (total v) t := by
  have hf := integral (drift v) t fun _ => (h.sm_drift ht).continuousAt
  have hg := integral (total v) t fun _ => (h.sm_total ht).continuousAt
  unfold mean
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one (hf.abs.intervalIntegrable ..)
      ((show Continuous (fun x => 3*total v (t,x)) from continuous_const.mul hg).intervalIntegrable ..)
      fun _ _ => price ..)

omit ht in
theorem growth (s : ℝ) (hs : s ∈ U) :
    mean (total v) s ≤ mean (total v) 0*exp (3*|s|) := by
  rcases le_total 0 s with ha|ha
  · have hm : MonotoneOn (fun t => - (exp (-(3*t))*mean (total v) t)) U := by
      apply increasing h.interval
      intro t ht
      refine ⟨_,(((hasDerivAt_id' t).const_mul 3).neg.exp.mul (h.adjusted ht)).neg,?_⟩
      simp only [Pi.neg_apply]
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (h.drift_le ht)).2
        (exp_pos (-(3*t))).le]
    have he := hm h.start hs ha
    simp only [mul_zero,neg_zero,exp_zero,one_mul,neg_le_neg_iff,exp_neg] at he
    rw [abs_of_nonneg ha,mul_comm]
    exact (inv_mul_le_iff₀ (exp_pos _)).mp he
  have hm : MonotoneOn (fun t => exp (3*t)*mean (total v) t) U := by
    apply increasing h.interval
    intro t ht
    refine ⟨_,((hasDerivAt_id' t).const_mul 3).exp.mul (h.adjusted ht),?_⟩
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (h.drift_le ht)).1
      (exp_pos (3*t)).le]
  have he := hm hs h.start ha
  simp only [mul_zero,exp_zero,one_mul] at he
  rw [abs_of_nonpos ha,mul_neg,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact he

theorem oscillation (hc : ∀ x, constraint v (0,x) = 0) (x y : ℝ) :
    |b v (t,x) - b v (t,y)| ≤ mean (wave v) t := by
  have h1 (r : ℝ) : |ang (b v) (t,r)| ≤ wave v (t,r) := by
    rw [wave,le_div_iff₀ (a_pos _ _),mul_comm,← abs_of_pos (a_pos _ _),← abs_mul]
    rw [eq_neg_of_add_eq_zero_left (h.propagate hc ht r),abs_neg]
    linarith [J_le v (t,r),abs_nonneg (J v (t,r))]
  have h2 (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
      |b v (t,y) - b v (t,x)| ≤ mean (wave v) t := by
    have hb := integral (ang (b v)) t fun _ => (second (h.sm_b ht) X).continuousAt
    have hw := integral (wave v) t fun _ => (h.sm_wave ht).continuousAt
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := y)
      (f := fun r => b v (t,r)) (f' := fun r => ang (b v) (t,r))
      (fun r _ => angular ((h.sm_b (p := (t,r)) ht).differentiableAt (by simp)))
      (hb.intervalIntegrable ..)]
    exact (intervalIntegral.abs_integral_le_integral_abs hxy).trans
      ((intervalIntegral.integral_mono_on hxy (hb.abs.intervalIntegrable ..)
        (hw.intervalIntegrable ..) (fun r _ => h1 r)).trans
          (intervalIntegral.integral_mono_interval hx hxy hy
            (Eventually.of_forall fun _ => wave_nonneg ..) (hw.intervalIntegrable ..)))
  obtain ⟨x',hx,he⟩ := (h.period ht).exists_mem_Ico one_pos x 0
  obtain ⟨y',hy,he'⟩ := (h.period ht).exists_mem_Ico one_pos y 0
  simp only [zero_add] at hx hy
  rw [show b v (t,x) = b v (t,x') from congrFun he 1,
    show b v (t,y) = b v (t,y') from congrFun he' 1]
  rcases le_total y' x' with hs|hs
  · exact h2 _ _ hy.1 hx.2.le hs
  rw [abs_sub_comm]
  exact h2 _ _ hx.1 hy.2.le hs

end Slab

end
end Tidal.AreaWave
