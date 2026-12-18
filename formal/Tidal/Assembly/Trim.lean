import Tidal.Assembly.Lag

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open Crossover
open scoped ENNReal

variable {δ d C σ : ℝ} {u : Flux.Base} {S D : Set ℝ}
    {N : Assembly δ d C σ u S} {l : S} {b : ℝ → ℝ}

/-- A moving allowance can diverge arbitrarily slowly. No regularity
of the allowance, or of the exceptional set it defines, is needed. -/
theorem Lag.trim (h : N.Lag) (hD : D ⊆ N.changes l) (hm : MeasurableSet D) (hd : RightFull D)
    (hb : Tendsto b atTop atTop) :
    ∃ V ⊆ D, MeasurableSet V ∧ RightFull V ∧
      ∀ ε ∈ V, (N.positions l ε).1 ≤ (N.positions l ε).2 + ⌈b (m ε)⌉₊ := by
  let F := {ε ∈ D | (N.positions l ε).2 + ⌈b (m ε)⌉₊ < (N.positions l ε).1}
  let H := toMeasurable volume F
  refine ⟨D \ H,sdiff_subset,hm.diff (measurableSet_toMeasurable ..),right_remove hd ?_,
    fun _ he => le_of_not_gt fun hg => he.2 (subset_toMeasurable _ _ ⟨he.1,hg⟩)⟩
  apply Metric.tendsto_nhds.mpr
  intro v hv
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 13/20) (by norm_num : (13/20:ℝ) < 1)).const_mul 19
  rw [mul_zero] at ht
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const hv).exists
  have hc := tendsto_nat_ceil_atTop.comp (hb.comp m_top)
  obtain ⟨t,hp,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hc.eventually (eventually_ge_atTop (3+k)))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with r hr hu
  have hr' : 0 < r := hr
  have hsub : Ioo 0 r ∩ F ⊆ Ioo 0 r ∩ {ε | ε ∈ N.changes l ∧
      (N.positions l ε).2+3+k ≤ (N.positions l ε).1} := by
    rintro ε ⟨hi,hε,hg⟩
    have : 3+k ≤ ⌈b (m ε)⌉₊ := he ⟨hi.1,hi.2.trans hu⟩
    exact ⟨hi,hD hε,by omega⟩
  unfold H
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),inter_comm,
    Measure.measure_toMeasurable_inter_of_sFinite measurableSet_Ioo,inter_comm,div_lt_iff₀ hr']
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((measure_mono hsub).trans ((h l).2 r hr' k))).trans_lt (mul_lt_mul_of_pos_right hk hr')

end
end Tidal.Letter.Assembly
