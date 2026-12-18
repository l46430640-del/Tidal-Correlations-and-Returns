import Tidal.Mixing.Operator

open Set Filter Topology Real
namespace Tidal.Mixing
noncomputable section
open BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! The same reverse weights are the Radon--Nikodym factors for
integration over inverse branches of the actual Gauss map. -/

variable {f : ℝ → ℝ} {A : Set ℝ}

theorem Test.integrable (hf : Test f) : Integrable f γ := by
  refine (integrable_const (1:ℝ)).mono' hf.meas.aestronglyMeasurable ?_
  filter_upwards [ae_gaussMeasure_mem_unit] with x hx
  have hh := hf.unit (Ioo_subset_Icc_self hx)
  rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
  exact hh.2

theorem Test.conversion (hf : Test f) (A : Set ℝ) :
    ∫ x in A, f x ∂γ = (∫⁻ x in A, ENNReal.ofReal (f x) ∂γ).toReal := by
  refine integral_eq_lintegral_of_nonneg_ae ?_ hf.meas.aestronglyMeasurable
  exact ae_restrict_of_ae (ae_gaussMeasure_mem_unit.mono fun _ hx =>
    (hf.unit (Ioo_subset_Icc_self hx)).1)

theorem one_branch (hf : Test f) (hA : MeasurableSet A) (j : ℕ) :
    ∫⁻ x in branch j '' (A ∩ J), ENNReal.ofReal (f x) ∂γ =
      ∫⁻ x in A, ENNReal.ofReal (weight j x*f (branch j x)) ∂γ := by
  have hB : MeasurableSet (A ∩ J) := hA.inter measurableSet_Ioo
  have hU : MeasurableSet (branch j '' (A ∩ J)) :=
    (measurableEmbedding_gaussInv _).measurableSet_image.mpr hB
  have hs : branch j '' (A ∩ J) ⊆ J := image_subset_iff.mpr fun _ hx => branch_open hx.2 j
  have hm : Measurable (fun x => weight j x*f (branch j x)) := (weight_meas j).mul (hf.meas.comp (branch_meas j))
  unfold γ gaussMeasure
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ measurable_gaussWeight.ennreal_ofReal
      hf.meas.ennreal_ofReal hU,Measure.restrict_restrict hU,inter_eq_left.mpr hs,
    setLIntegral_withDensity_eq_setLIntegral_mul _ measurable_gaussWeight.ennreal_ofReal
      hm.ennreal_ofReal hA,Measure.restrict_restrict hA]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f := branch j) (f' := deriv (branch j)) hB
    (fun x hx => (hasDerivAt_gaussInv (by simp : 1 ≤ (j:ℝ)+1)
      hx.2.1.le).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (measurableEmbedding_gaussInv _).injective.injOn]
  apply setLIntegral_congr_fun hB
  intro x hx
  have ht : x ∈ I := Ioo_subset_Icc_self hx.2
  simp only [Pi.mul_apply]
  rw [← mul_assoc,mul_comm (ENNReal.ofReal |deriv (branch j) x|),
    ← ENNReal.ofReal_mul' (abs_nonneg _),← density ht,
    ENNReal.ofReal_mul (positive ht j).le,ENNReal.ofReal_mul (positive ht j).le]
  ring

theorem dual (hf : Test f) (hA : MeasurableSet A) :
    ∫ x in gaussMap ⁻¹' A, f x ∂γ = ∫ x in A, P f x ∂γ := by
  rw [hf.conversion,hf.image.conversion,Measure.restrict_congr_set (gaussMap_preimage_ae A),
    lintegral_iUnion (fun j => (measurableEmbedding_gaussInv _).measurableSet_image.mpr
      (hA.inter measurableSet_Ioo)) (gauss_inverse_images_disjoint inter_subset_right)]
  have he := one_branch hf hA
  unfold branch at he
  simp_rw [he]
  congr 1
  change (∑' j, ∫⁻ x in A, ENNReal.ofReal (weight j x*f (branch j x)) ∂γ) = _
  rw [← lintegral_tsum (μ := γ.restrict A) (f := fun j x => ENNReal.ofReal (weight j x*f (branch j x)))
    (fun j => ((weight_meas j).mul (hf.meas.comp (branch_meas j))).ennreal_ofReal.aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae ae_gaussMeasure_mem_unit] with x hx
  have ht : x ∈ I := Ioo_subset_Icc_self hx
  exact (ENNReal.ofReal_tsum_of_nonneg (fun j =>
    mul_nonneg (positive ht j).le (hf.unit (branch_mem ht j)).1) (hf.sum ht).summable).symm

theorem adjoint (hf : Test f) (hA : MeasurableSet A) (n : ℕ) :
    ∫ x in gaussMap^[n] ⁻¹' A, f x ∂γ = ∫ x in A, P^[n] f x ∂γ := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ,preimage_comp,dual hf ((measurable_gaussMap.iterate n) hA),
      ih hf.image,Function.iterate_succ_apply]

theorem stationary (hf : Test f) (n : ℕ) :
    ∫ x, P^[n] f x ∂γ = ∫ x, f x ∂γ := by
  simpa using (adjoint hf MeasurableSet.univ n).symm

end
end Tidal.Mixing
