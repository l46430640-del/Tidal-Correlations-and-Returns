import Tidal.Mixing.Strong

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX MeasureTheory Deviation
open scoped Classical ENNReal

open Mixing (J I)

/-- Divergence for intervals, including nonmonotone and alternating
targets. It is just the one-coordinate case of the counting theorem. -/
theorem returns {U : ℕ → Set ℝ} (hu : ∀ i, U i ⊆ J) (hm : ∀ i, MeasurableSet (U i))
    (hc : ∀ i, OrdConnected (U i)) (hd : ¬Summable fun i => volume.real (U i)) :
    ∀ᵐ x ∂phase, ∃ᶠ i in atTop, gaussMap^[i] x ∈ U i := by
  let A : Mixing.Targets := fun i => U i ×ˢ J
  have ha : Mixing.Good A := by
    intro i
    refine ⟨(hm i).prod measurableSet_Ioo,fun p h =>
      ⟨Ioo_subset_Icc_self (hu _ h.1),Ioo_subset_Icc_self h.2⟩,?_,?_⟩
    · exact fun x => ⟨fun _ h _ h' _ hz => ⟨h.1,h.2.1.trans_le hz.1,hz.2.trans_lt h'.2.2⟩⟩
    exact fun y => ⟨fun _ h _ h' _ hz => ⟨(hc i).out h.1 h'.1 hz,h.2⟩⟩
  have he (i : ℕ) : volume.real (U i) ≤ 4*invariant.real (A i) := by
    have ht := (Recurrence.compare_area (A i)).1
    have ha : phase J = 1 := by
      rw [phase,J,Measure.restrict_apply' measurableSet_Ioo,inter_self,Real.volume_Ioo]
      simp
    unfold A at ht
    rwa [area,measureReal_def,Measure.prod_prod,ha,mul_one,phase,
      Measure.restrict_apply' measurableSet_Ioo,inter_eq_self_of_subset_left (hu i)] at ht
  have ht : Tendsto (Mixing.mean A) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    have hx : ∃ n, b ≤ Mixing.mean A n := by
      by_contra! hn
      apply hd
      refine summable_of_sum_range_le (c := 4*b) (fun _ => measureReal_nonneg) fun n =>
        (Finset.sum_le_sum (fun i _ => he i)).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hn n).le (by norm_num)
    obtain ⟨n,hn⟩ := hx
    exact (eventually_ge_atTop n).mono fun _ hh => hn.trans (Mixing.mean_mono A hh)
  filter_upwards [Measure.ae_ae_of_ae_prod (Mixing.strong ha ht)] with x hx
  obtain ⟨y,hy⟩ := hx.exists
  have hl : Tendsto (fun n => Mixing.hits A n (x,y)) atTop atTop := by
    apply (hy.pos_mul_atTop one_pos ht).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  by_contra h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp h)
  have freeze : ∀ n ≥ N, Mixing.hits A n (x,y) = Mixing.hits A N (x,y) := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hn' : (x,y) ∉ Mixing.event A n := fun h => hN _ hn h.1
      rw [Mixing.hits,Finset.sum_range_succ,Mixing.mark,indicator_of_notMem hn',add_zero]
      exact ih
  obtain ⟨n,hn,hv⟩ := ((eventually_ge_atTop N).and
    (hl.eventually (eventually_gt_atTop (Mixing.hits A N (x,y))))).exists
  exact hv.ne (freeze n hn).symm

end
end Tidal.Streak
