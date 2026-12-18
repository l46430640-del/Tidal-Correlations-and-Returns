import Tidal.Ranks.Empirical

open Set Filter Topology Real
namespace Tidal.Ranks
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! Logarithmic rank transports Gauss measure to uniform measure.
The two joint laws agree on their marginals and are mutually singular. -/

def rank (x : ℝ) := log (1+x)/log 2
def ranks (p : Pair) := (rank p.1, rank p.2)
def side (x : ℝ) := (x,x)

theorem rank_meas : Measurable rank :=
  (measurable_const.add measurable_id).log.div measurable_const
theorem ranks_meas : Measurable ranks :=
  (rank_meas.comp measurable_fst).prodMk (rank_meas.comp measurable_snd)
theorem side_meas : Measurable side := measurable_id.prodMk measurable_id

theorem rank_cont {x : ℝ} (hx : 0 ≤ x) : ContinuousAt rank x :=
  ((continuousAt_const.add continuousAt_id).log (by simp; linarith)).div_const _

theorem rank_range {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : rank x ∈ Ioo (0:ℝ) 1 := by
  have ht : 1 < 1+x := by linarith [hx.1]
  exact ⟨div_pos (log_pos ht) log_two_pos,(div_lt_one log_two_pos).mpr
    (log_lt_log (by linarith) (by linarith [hx.2]))⟩

theorem rank_le {t x : ℝ} (hx : 0 ≤ x) : rank x ≤ t ↔ x ≤ exp (t*log 2)-1 := by
  rw [rank,div_le_iff₀ log_two_pos,log_le_iff_le_exp (by positivity)]
  constructor <;> intro <;> linarith

theorem uniform : MeasurePreserving rank gaussMeasure phase := by
  refine ⟨rank_meas,Measure.ext_of_Iic _ _ fun t => ?_⟩
  rw [Measure.map_apply rank_meas measurableSet_Iic]
  rcases le_or_gt t 0 with h|h
  · have ha : rank ⁻¹' Iic t =ᵐ[gaussMeasure] (∅ : Set ℝ) := by
      filter_upwards [ae_gaussMeasure_mem_unit] with x hx
      exact propext ⟨fun hh => ((rank_range hx).1.not_ge (le_trans hh h)).elim,False.elim⟩
    rw [measure_congr ha,measure_empty,Measure.restrict_apply measurableSet_Iic,
      show Iic t ∩ Ioo 0 1 = ∅ from eq_empty_of_forall_notMem
        fun _ hx => hx.2.1.not_ge (hx.1.trans h),measure_empty]
  rcases le_or_gt 1 t with hu|hu
  · have ha : rank ⁻¹' Iic t =ᵐ[gaussMeasure] univ := by
      filter_upwards [ae_gaussMeasure_mem_unit] with x hx
      exact propext ⟨fun _ => mem_univ x,fun _ => (rank_range hx).2.le.trans hu⟩
    rw [measure_congr ha,measure_univ,Measure.restrict_apply measurableSet_Iic,
      inter_eq_self_of_subset_right (fun _ hx => hx.2.le.trans hu),Real.volume_Ioo]
    simp
  let a := exp (t*log 2)-1
  have h0 : 0 < a := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos h log_two_pos))
  have h1 : a < 1 := by
    have he := exp_lt_exp.mpr (mul_lt_of_lt_one_left log_two_pos hu)
    rw [exp_log (by norm_num)] at he
    unfold a
    linarith
  have ha : rank ⁻¹' Iic t =ᵐ[gaussMeasure] Ioo 0 a := by
    filter_upwards [ae_gaussMeasure_mem_unit,off a] with x hx hh
    exact propext ⟨fun he => ⟨hx.1,lt_of_le_of_ne ((rank_le hx.1.le).mp he) hh⟩,
      fun he => (rank_le hx.1.le).mpr he.2.le⟩
  rw [measure_congr ha,gaussMeasure_Ioo le_rfl h0.le h1.le,
    show 1+a = exp (t*log 2) by unfold a; ring,log_exp,add_zero,log_one,sub_zero,
    mul_div_cancel_right₀ _ log_two_pos.ne',Measure.restrict_apply measurableSet_Iic,
    show Iic t ∩ Ioo 0 1 = Ioc 0 t by
      ext x
      exact ⟨fun hx => ⟨hx.2.1,hx.1⟩,fun hx => ⟨hx.2,hx.1,hx.2.trans_lt hu⟩⟩,
    Real.volume_Ioc,sub_zero]

theorem area_law : invariant.map ranks = area := (uniform.prod uniform).map_eq

theorem diagonal_law : diagonal.map ranks = phase.map side := by
  rw [diagonal,Measure.map_map ranks_meas mirror_meas,
    show ranks ∘ mirror = side ∘ rank ∘ Prod.fst from rfl,
    ← Measure.map_map side_meas (rank_meas.comp measurable_fst),
    ← Measure.map_map rank_meas measurable_fst,invariant,Measure.map_fst_prod,measure_univ,
    one_smul,uniform.map_eq]

theorem singular : invariant.map ranks ⟂ₘ diagonal.map ranks := by
  rw [area_law,diagonal_law]
  let D := {p : Pair | p.1 = p.2}
  have hm : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  refine ⟨D,hm,?_,?_⟩
  · rw [area,Measure.prod_apply hm]
    have he (x : ℝ) : Prod.mk x ⁻¹' D = {x} := by ext y; simp [D,eq_comm]
    simp [he]
  rw [Measure.map_apply side_meas hm.compl]
  simp [side,D,preimage]

def allEntries : Alignment := Finset.range
theorem all_matched : Matching allEntries allEntries := by
  refine ⟨fun _ => Finset.Subset.refl _,fun _ => Finset.Subset.refl _,fun _ => rfl,?_⟩
  simp [allEntries]

theorem all_indices (n i : ℕ) : indices n (allEntries n) i = i :=
  Crossover.range_index n i

variable {k : ℕ} {p : Pair} {μ : Measure Pair} [IsProbabilityMeasure μ]
  {s t : Alignment} {X Y : ℕ → ℝ} {C : ℝ}

def ranksOf (w : Window k) := fun i => ranks (w i)
def blocks (μ : Measure Pair) (k : ℕ) := μ.map (fun q => ranksOf (ideal k q))

theorem ranks_cont (hp : Valid p) : ContinuousAt ranks p :=
  ((rank_cont hp.1.1.1.le).comp continuousAt_fst).prodMk
    ((rank_cont hp.2.1.1.le).comp continuousAt_snd)

theorem blocks_meas (k : ℕ) : Measurable fun q => ranksOf (ideal k q) :=
  measurable_pi_lambda _ fun i => ranks_meas.comp (measurable_moves i i)

theorem Along.blocks_limit (h : Along p μ s t) (hx : Follows p.1 X) (hy : Follows p.2 Y)
    {F : Window k → ℝ} (hm : Measurable F) (hf : ∀ z, |F z| ≤ C)
    (hc : ∀ᵐ w ∂blocks μ k, ContinuousAt F w) :
    Tendsto (average F (rank ∘ X) (rank ∘ Y) s t) atTop (𝓝 (∫ w, F w ∂blocks μ k)) := by
  have ha := ae_of_ae_map (blocks_meas k).aemeasurable hc
  rw [blocks,integral_map (blocks_meas k).aemeasurable hm.aestronglyMeasurable]
  apply h.limit hx hy (F := fun w => F (ranksOf w)) (fun _ => hf _)
  filter_upwards [ha,h.ae] with q hq he
  apply hq.comp (f := ranksOf)
  apply continuousAt_pi.mpr
  intro i
  exact (ranks_cont (regular_ideal he k i)).comp (f := fun w : Window k => w i)
    (continuousAt_apply i (ideal k q))

def mean (F : Pair → ℝ) (X Y : ℕ → ℝ) (s t : Alignment) :=
  average (k := 1) (fun w => F (w 0)) X Y s t

theorem mean_all (F : Pair → ℝ) (X Y : ℕ → ℝ) (n : ℕ) :
    mean F X Y allEntries allEntries n =
      (∑ i ∈ Finset.range n, F (X i,Y i))/n := by
  simp only [mean,average,sample,all_indices,Fin.val_zero,Nat.add_zero,
    show (allEntries n).card = n from Finset.card_range _]

theorem Along.ranks_limit (h : Along p μ s t) (hx : Follows p.1 X) (hy : Follows p.2 Y)
    {F : Pair → ℝ} (hm : Measurable F) (hf : ∀ z, |F z| ≤ C)
    (hc : ∀ᵐ z ∂μ.map ranks, ContinuousAt F z) :
    Tendsto (mean F (rank ∘ X) (rank ∘ Y) s t) atTop (𝓝 (∫ z, F z ∂μ.map ranks)) := by
  have ha := ae_of_ae_map ranks_meas.aemeasurable hc
  rw [integral_map ranks_meas.aemeasurable hm.aestronglyMeasurable]
  apply h.limit hx hy (k := 1) (F := fun w => F (ranks (w 0))) (fun _ => hf _)
  filter_upwards [ha,h.ae] with q hq he
  have ht : ContinuousAt ranks (ideal 1 q 0) := ranks_cont (regular_ideal he 1 0)
  have hf' := ht.comp (f := fun w : Window 1 => w 0) (continuousAt_apply 0 (ideal 1 q))
  exact hq.comp (f := fun w : Window 1 => ranks (w 0)) hf'

theorem Resolved.area_limit (h : Resolved p) (hx : Follows p.1 X) (hy : Follows p.2 Y)
    (hs : Matching s t) {F : Pair → ℝ} (hm : Measurable F) (hf : ∀ z, |F z| ≤ C)
    (hc : ∀ᵐ z ∂area, ContinuousAt F z) :
    Tendsto (mean F (rank ∘ X) (rank ∘ Y) s t) atTop (𝓝 (∫ z, F z ∂area)) := by
  rw [← area_law] at hc ⊢
  exact (h.along hs).ranks_limit hx hy hm hf hc

theorem Resolved.diag_limit (h : Resolved p) (hx : Follows p.1 X) (hy : Follows p.1 Y)
    (hs : Matching s s) {F : Pair → ℝ} (hm : Measurable F) (hf : ∀ z, |F z| ≤ C)
    (hc : ∀ᵐ x ∂phase, ContinuousAt F (x,x)) :
    Tendsto (mean F (rank ∘ X) (rank ∘ Y) s s) atTop (𝓝 (∫ x, F (x,x) ∂phase)) := by
  have ha : ∀ᵐ z ∂diagonal.map ranks, ContinuousAt F z := by
    rw [diagonal_law]
    exact (ae_map_iff side_meas.aemeasurable (measurableSet_of_continuousAt F)).mpr hc
  have ht := (h.diag hs).ranks_limit hx hy hm hf ha
  rw [diagonal_law,integral_map side_meas.aemeasurable hm.aestronglyMeasurable] at ht
  exact ht

end
end Tidal.Ranks
