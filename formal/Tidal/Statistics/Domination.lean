import BianchiIX.Statistics.GaussErgodic

open BianchiIX Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Tidal
noncomputable section

theorem gauss_volume_lower {s : Set ℝ} (hs : MeasurableSet s) :
    gaussMeasure s * ENNReal.ofReal (Real.log 2) ≤ volume (Ioo (0 : ℝ) 1 ∩ s) := by
  have h := Measure.le_iff'.mp gaussMeasure_bounds.2 s
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, inter_comm] at h
  refine (mul_le_mul_left h _).trans ?_
  rw [mul_right_comm, ← ENNReal.ofReal_mul (one_div_pos.mpr log_two_pos).le,
    one_div_mul_cancel log_two_pos.ne', ENNReal.ofReal_one, one_mul]

/-- Cylinder distortion forces a full section as soon as each word
transports some set of mass uniformly bounded below into the section. -/
theorem full_section {S : Set ℝ} (hS : MeasurableSet S) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hh : ∀ w : List ℕ, (∀ a ∈ w, 1 ≤ a) → ∃ A : Set ℝ, MeasurableSet A ∧
      c ≤ volume (Ioo (0:ℝ) 1 ∩ A) ∧ ∀ y ∈ Ioo (0:ℝ) 1, y ∈ A → gaussWord w y ∈ S) :
    gaussMeasure Sᶜ = 0 := by
  let U := Ioo (0 : ℝ) 1
  let B := U ∩ S
  have hB : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [U]) (measure_mono (show B ⊆ U from inter_subset_left))
  let : (volume.restrict B).Regular := Measure.Regular.restrict_of_measure_ne_top hB
  have dom : ((1 / 2 : ℝ≥0∞) * c) • volume.restrict U ≤ volume.restrict B := by
    apply measure_le_of_gaussCylinder_bounds
    · apply Measure.ae_smul_measure_le
      exact (ae_restrict_mem measurableSet_Ioo).and
        (volume_restrict_absolutelyContinuous_gaussMeasure.ae_le ae_gaussMeasure_irrational)
    intro w _ hw
    have hwU : gaussCylinder w ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩
      exact gaussWord_mem_open_unit w hw hy
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_gaussCylinder w),
      Measure.restrict_apply (measurableSet_gaussCylinder w), inter_eq_left.mpr hwU, mul_right_comm]
    obtain ⟨A,hA,hc',hw'⟩ := hh w hw
    refine (mul_le_mul_right hc' _).trans ?_
    refine (gaussWord_image_measure_ge w hw
      (measurableSet_Ioo.inter hA) inter_subset_left).trans ?_
    apply measure_mono
    rintro _ ⟨y, ⟨hy, hm⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩,gaussWord_mem_open_unit w hw hy,hw' y hy hm⟩
  have hempty : Sᶜ ∩ B = ∅ := by
    ext y
    simp only [B, mem_inter_iff, mem_compl_iff, mem_empty_iff_false]
    tauto
  have hz := Measure.le_iff'.mp dom Sᶜ
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (s := B) hS.compl, hempty,
    measure_empty] at hz
  have hr : (1/2:ℝ≥0∞)*c ≠ 0 := mul_ne_zero (by norm_num) hc
  exact gaussMeasure_absolutelyContinuous
    ((mul_eq_zero.mp (le_antisymm hz bot_le)).resolve_left hr)

end
end Tidal
