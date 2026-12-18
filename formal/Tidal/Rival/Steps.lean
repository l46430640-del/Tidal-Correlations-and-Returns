import Tidal.Streak.Direction

open Set Filter Topology Real
namespace Tidal.Rival
noncomputable section
open BianchiIX Entropy MeasureTheory Crossover
open scoped ENNReal

variable {S D E : Set ℝ} {U : ℝ → Set ℝ} {P : ℝ → Prop}

theorem cut (h : RightFull D) (he : ∀ᶠ ε in 𝓝[D] 0, P ε) :
    RightFull {ε ∈ D | P ε} := by
  obtain ⟨v,hv,hu⟩ := Metric.mem_nhdsWithin_iff.mp he
  have hh : RightFull (Ioo 0 v) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_lt_nhds hv).filter_mono nhdsWithin_le_nhds] with r hr
    have h' : Ioo 0 r ∩ (Ioo 0 v)ᶜ = (∅ : Set ℝ) :=
      eq_empty_of_forall_notMem fun _ hx => hx.2 (Ioo_subset_Ioo_right hr.le hx.1)
    rw [h']
    simp
  have hm := Streak.full_inter h hh
  apply squeeze_zero' _ _ hm
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (le_of_lt hr)
  filter_upwards [self_mem_nhdsWithin] with r hr
  apply div_le_div_of_nonneg_right _ (le_of_lt hr)
  apply ENNReal.toReal_mono
    (ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono (inter_subset_left : _ ⊆ Ioo 0 r)))
  refine measure_mono (inter_subset_inter_right _ (compl_subset_compl.mpr ?_))
  intro ε hε
  exact ⟨hε.1,hu (show ε ∈ Metric.ball 0 v ∩ D from ⟨by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hε.2.1]
    exact hε.2.2,hε.1⟩)⟩

def Full (D : Set ℝ) (t : ℝ) :=
  ∀ r ∈ Ioo (0:ℝ) t, (volume (Ioo 0 r ∩ Dᶜ)).toReal < r/4

/-- Freeze a cutoff on a positive part of a set of bases, without
a joint measurability assumption on the restrictions. -/
theorem freeze {F : ℝ → ℝ → Prop} (hp : 0 < volume E)
    (hu : ∀ x ∈ E, ∀ᶠ r in 𝓝[>] (0:ℝ), F x r) :
    ∃ H ⊆ E, 0 < volume H ∧ ∃ t > 0, ∀ x ∈ H, ∀ r ∈ Ioo (0:ℝ) t, F x r := by
  let H (n : ℕ) := {x ∈ E | ∀ r ∈ Ioo (0:ℝ) (1/(n+1)), F x r}
  have h : E ⊆ ⋃ n, H n := by
    intro x hx
    obtain ⟨d,hd,h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hu x hx)
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
      (show 0 < d from hd)).exists
    exact mem_iUnion.mpr ⟨n,hx,fun _ hr => h' (Ioo_subset_Ioo_right hn hr)⟩
  have hn : ∃ n, 0 < volume (H n) := by
    by_contra! hh
    have hv := hp.trans_le (measure_mono h)
    rw [measure_iUnion_null fun i => nonpos_iff_eq_zero.mp (hh i)] at hv
    exact lt_irrefl _ hv
  obtain ⟨n,hn⟩ := hn
  exact ⟨H n,fun _ hx => hx.1,hn,_,by positivity,fun _ hx => hx.2⟩

theorem uniform (hp : 0 < volume E) (hu : ∀ x ∈ E, RightFull (U x)) :
    ∃ H ⊆ E, 0 < volume H ∧ ∃ t > 0, ∀ x ∈ H, Full (U x) t := by
  refine freeze (F := fun x r => (volume (Ioo 0 r ∩ (U x)ᶜ)).toReal < r/4) hp ?_
  intro x hx
  filter_upwards [self_mem_nhdsWithin,
    (hu x hx).eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with r hr ht
  linarith only [(div_lt_iff₀ (show 0 < r from hr)).mp ht]

theorem step {r t : ℝ} (hD : Full D t) (hE : Full E t) (hr : r ∈ Ioo (0:ℝ) t) :
    ∃ ε ∈ D ∩ E, ε ∈ Ioo (r/2) r := by
  by_contra! h
  have hs : Ioo (r/2) r ⊆ (Ioo 0 r ∩ Dᶜ) ∪ (Ioo 0 r ∩ Eᶜ) := by
    intro ε hε
    have ht := show ε ∈ Ioo (0:ℝ) r from ⟨(half_pos hr.1).trans hε.1,hε.2⟩
    by_cases hd : ε ∈ D
    · exact .inr ⟨ht,fun he => h ε ⟨hd,he⟩ hε⟩
    exact .inl ⟨ht,hd⟩
  have ht := (measureReal_mono (μ := volume) hs
    (ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono (union_subset inter_subset_left inter_subset_left : _ ⊆ Ioo 0 r)))).trans
        (measureReal_union_le ..)
  rw [Real.volume_real_Ioo,max_eq_left (by linarith only [hr.1]),measureReal_def,
    measureReal_def] at ht
  linarith only [ht,hD _ hr,hE _ hr]

end
end Tidal.Rival
