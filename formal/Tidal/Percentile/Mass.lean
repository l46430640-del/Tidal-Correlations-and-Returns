import Tidal.Percentile.Law

open Set Filter Topology Real
namespace Tidal.Percentile
noncomputable section
open BianchiIX Entropy Deviation MeasureTheory
open scoped Classical ENNReal

def lower (s t : ℝ) := Ranks.ranks ⁻¹' (Iic s ×ˢ Iic t)

def mass (w : ℝ) (E : Set Pair) :=
  (1-w)*Ranks.diagonal.real E + w*invariant.real E

theorem margin (s : ℝ) : phase.real (Iic s) = cap s := by
  rw [Measure.real_def,phase,Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge s 1 with h|h
  · rw [show Iic s ∩ Ioo (0:ℝ) 1 = Ioc 0 s by
      exact Set.ext fun _ => ⟨fun x => ⟨x.2.1,x.1⟩,fun x => ⟨x.2,x.1,x.2.trans_lt h⟩⟩,
      ← Measure.real_def,Real.volume_real_Ioc,cap,min_eq_right h.le,sub_zero,max_comm]
  rw [inter_eq_self_of_subset_right (fun _ hx => hx.2.le.trans h),← Measure.real_def,
    Real.volume_real_Ioo,cap,min_eq_left h]
  norm_num

theorem rectangle (w s t : ℝ) : mass w (lower s t) = law w s t := by
  have hm : MeasurableSet (Iic s ×ˢ Iic t) := measurableSet_Iic.prod measurableSet_Iic
  unfold mass lower law
  rw [Measure.real_def,Measure.real_def,← Measure.map_apply Ranks.ranks_meas hm,
    ← Measure.map_apply Ranks.ranks_meas hm,Ranks.diagonal_law,Ranks.area_law,
    Measure.map_apply Ranks.side_meas hm,area,Measure.prod_prod,ENNReal.toReal_mul]
  have he : Ranks.side ⁻¹' (Iic s ×ˢ Iic t) = Iic (min s t) := by
    exact Set.ext fun (p : ℝ) => show p ≤ s ∧ p ≤ t ↔ p ≤ min s t from le_min_iff.symm
  rw [he,← Measure.real_def,← Measure.real_def,← Measure.real_def,margin,margin,margin]
  have hc : Monotone cap := fun u v huv =>
    max_le_max le_rfl (min_le_min le_rfl huv)
  rw [hc.map_min]

theorem mass_mono {w : ℝ} {E F : Set Pair} (hw : w ∈ Icc (0:ℝ) 1)
    (h : ∀ p, Valid p → p ∈ E → p ∈ F) : mass w E ≤ mass w F := by
  have mono (μ : Measure Pair) [IsProbabilityMeasure μ] (hv : ∀ᵐ p ∂μ, Valid p) :
      μ.real E ≤ μ.real F :=
    ENNReal.toReal_mono (measure_ne_top μ F) (measure_mono_ae (hv.mono h))
  exact add_le_add (mul_le_mul_of_nonneg_left (mono _ Ranks.diagonal_valid) (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (mono _ valid_inv) hw.1)

end
end Tidal.Percentile
