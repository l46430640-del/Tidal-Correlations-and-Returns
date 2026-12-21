import Tidal.Surge.Return

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn Shadow
variable {o : Orbit} {t u v x y d K b : ℝ} {a : Train} {i j : ℕ}

theorem error_limit : Tendsto (fun d : ℝ => 21*(2+log (1+4*d))/d) atTop (𝓝 0) := by
  have hd : Tendsto (fun d : ℝ => 1+4*d) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4))
  have hc := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hd).mul
    (((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_id (α := ℝ))).add_const 4)
  have he := (((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_id (α := ℝ))).add hc).const_mul 21
  simp only [zero_mul,add_zero,mul_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  simp only [id_eq,Function.comp_apply]
  field_simp

theorem follows (a : Train) :
    Tendsto (fun i => a.r (i+1)-kasner (a.r i)) atTop (𝓝 0) := by
  have hd : Tendsto a.d atTop atTop := a.o.amplitude.comp (Orbit.sequence_atTop a.chain)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have he := (error_limit.comp hd).sqrt
  rw [sqrt_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => abs_nonneg _)
  filter_upwards [hd.eventually (eventually_ge_atTop 1)] with i hi
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  have hb : (a.r (i+1) - kasner (a.r i))^2 ≤ 21*(2+log (1+4*a.d i))/a.d i :=
    (le_div_iff₀' (zero_lt_one.trans_le hi)).mpr (a.result i hi).2.2.2.1
  rw [sq_abs,Function.comp_apply,sq_sqrt ((sq_nonneg _).trans hb)]
  exact hb

theorem successor {j : ℕ → ℕ} (a : Train) (ht : Tendsto j atTop atTop)
    (hx : Tendsto (a.r ∘ j) atTop (𝓝 x)) (hp : 0 < x) (h : x < 1) :
    Tendsto (a.r ∘ (fun k => j k+1)) atTop (𝓝 (kasner x)) := by
  have hk : ContinuousAt kasner x :=
    (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr h).ne').min
      ((continuousAt_const.sub continuousAt_id).div continuousAt_id hp.ne')
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    ((follows a).comp ht).add (hk.tendsto.comp hx)

theorem maximal {j : ℕ → ℕ} (a : Train) (ht : Tendsto j atTop atTop)
    (he : Tendsto (a.r ∘ j) atTop (𝓝 x)) : x ≤ limsup a.r atTop := by
  by_contra! hn
  obtain ⟨c,hc,hc'⟩ := exists_between hn
  obtain ⟨k,hl,hu⟩ := ((he.eventually (lt_mem_nhds hc')).and
    (ht.eventually (eventually_lt_of_limsup_lt hc (upper a)))).exists
  exact not_lt_of_ge (le_of_lt hu) hl

theorem restrict (a : Train) (h : limsup a.r atTop < 1) :
    kasner (limsup a.r atTop) ≤ limsup a.r atTop := by
  obtain ⟨j,hj,ht⟩ := exists_seq_tendsto_limsup (lower a) (upper a)
  exact maximal a ((tendsto_add_atTop_nat 1).comp ht)
    (successor a ht hj (positive_phase a) h)

theorem golden (a : Train) : (√5-1)/2 ≤ limsup a.r atTop := by
  have hp := positive_phase a
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  by_contra! h
  have hu : limsup a.r atTop < 1 := by nlinarith
  rcases min_le_iff.mp (restrict a hu) with hl|hl
  · rw [div_le_iff₀ (sub_pos.mpr hu)] at hl
    nlinarith only [hl,sq_pos_of_pos hp]
  rw [div_le_iff₀ hp] at hl
  nlinarith only [hs,hl,pow_lt_pow_left₀
    (show 2*limsup a.r atTop+1 < √5 by linarith) (by positivity) (by decide : (2:ℕ) ≠ 0)]

theorem strong (a : Train) : ∃ᶠ i in atTop, 1/2 < a.r i := by
  apply frequently_lt_of_lt_limsup (lower a)
  exact lt_of_lt_of_le (by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5),sqrt_nonneg (5:ℝ)])
    (golden a)

end
end Tidal.Surge
