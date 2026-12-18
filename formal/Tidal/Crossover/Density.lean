import Tidal.Crossover.Depth

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! Sparse holes between successive depth scales. Each exceptional
piece stays away from zero. Its relative cost is summable. -/

variable {D E : Set ℝ} {c t : ℕ → ℝ} {A : ℕ → Set ℝ}

theorem right_remove (hd : RightFull D) (he :
    Tendsto (fun r : ℝ => (volume (Ioo 0 r ∩ E)).toReal / r) (𝓝[>] 0) (𝓝 0)) :
    RightFull (D \ E) := by
  have h := Tendsto.add hd he
  rw [add_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (le_of_lt hr)
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (le_of_lt hr)
  have hs : Ioo 0 r ∩ (D \ E)ᶜ ⊆ (Ioo 0 r ∩ Dᶜ) ∪ (Ioo 0 r ∩ E) := by
    rw [compl_sdiff,union_comm E,inter_union_distrib_left]
  exact (measureReal_mono hs (ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    (measure_mono (union_subset inter_subset_left inter_subset_left : _ ⊆ Ioo 0 r)))).trans
    (measureReal_union_le _ _)

theorem trim (ht : ∀ k, 0 < t k) (hc : ∀ k, 0 ≤ c k)
    (hs : Summable c) (hA : ∀ᶠ k in atTop, volume (A k) ≤ ENNReal.ofReal (t k*c k))
    (hd : RightFull D) (hm : MeasurableSet D) :
    ∃ E ⊆ D, MeasurableSet E ∧ RightFull E ∧ ∀ᶠ k in atTop, ∀ ε ∈ E, t k ≤ ε → ε ∉ A k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hA
  let V := fun k => Ici (t k) ∩ toMeasurable volume (A k)
  let U := ⋃ i, V (i+N)
  refine ⟨D \ U,sdiff_subset, hm.diff (MeasurableSet.iUnion fun _ =>
    measurableSet_Ici.inter (measurableSet_toMeasurable ..)),right_remove hd ?_,?_⟩
  · let g : ℝ → ℕ → ℝ := fun r i => if t (i+N) < r then c (i+N) else 0
    have hg (r : ℝ) (i : ℕ) : 0 ≤ g r i := by unfold g; split; exact hc _; exact le_rfl
    have hb (r : ℝ) (i : ℕ) : ‖g r i‖ ≤ c (i+N) := by
      rw [Real.norm_of_nonneg (hg _ _)]
      unfold g
      split; exact le_rfl; exact hc _
    have hz (i : ℕ) : Tendsto (fun r => g r i) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_lt_nhds (ht (i+N))).filter_mono nhdsWithin_le_nhds] with r hr
      exact (if_neg hr.not_gt).symm
    have hs' := (summable_nat_add_iff N).mpr hs
    have hu := tendsto_tsum_of_dominated_convergence (f := g) (g := fun _ => 0)
      hs' hz (Eventually.of_forall hb)
    rw [tsum_zero] at hu
    apply squeeze_zero' _ _ hu
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_nonneg ENNReal.toReal_nonneg (le_of_lt hr)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    have hi (i : ℕ) : volume (Ioo 0 r ∩ V (i+N)) ≤ ENNReal.ofReal (r*g r i) := by
      unfold g
      split
      next h =>
        refine (measure_mono (inter_subset_right.trans inter_subset_right)).trans ?_
        rw [measure_toMeasurable]
        exact (hN _ (Nat.le_add_left _ _)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h.le (hc _)))
      next h =>
        rw [show Ioo 0 r ∩ V (i+N) = ∅ from eq_empty_of_forall_notMem fun _ h' =>
          h (lt_of_le_of_lt h'.2.1 h'.1.2),measure_empty]
        exact zero_le
    rw [div_le_iff₀ hr0,mul_comm]
    have ht' := Summable.of_norm_bounded hs' (hb r)
    have hh : volume (Ioo 0 r ∩ U) ≤ ENNReal.ofReal (r*∑' i, g r i) := by
      unfold U
      rw [inter_iUnion,← tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg hr0.le (hg r i)) (ht'.mul_left r)]
      exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hi)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hr0.le (tsum_nonneg (hg _))))
  filter_upwards [eventually_ge_atTop N] with k hk ε hε htε h
  apply hε.2
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact mem_iUnion.mpr ⟨i,htε,subset_toMeasurable _ _ h⟩

end
end Tidal.Crossover
