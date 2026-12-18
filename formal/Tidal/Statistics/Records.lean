import Tidal.Statistics.Paired
import BianchiIX.Statistics.GaussTypical

open BianchiIX Filter MeasureTheory Set
open scoped Topology ENNReal

/-!
Common conull sets for the diagonal and product frequency matrices, all
fixed offsets and all pairs of continued fraction cylinders. The inputs
here are phases; they are not the data of a spacetime.
-/

namespace Tidal
noncomputable section
open scoped Classical

def cell : Bool → Set ℝ
  | true => Iio (Real.sqrt 2 - 1)
  | false => (Iio (Real.sqrt 2 - 1))ᶜ

theorem measurable_cell (i : Bool) : MeasurableSet (cell i) := by
  cases i
  · exact measurableSet_Iio.compl
  · exact measurableSet_Iio

theorem fair (i : Bool) : (gaussMeasure (cell i)).toReal = 1 / 2 := by
  have hs : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hu : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have ht : (gaussMeasure (cell true)).toReal = 1 / 2 := by
    have he : cell true =ᵐ[gaussMeasure] Ioo (0 : ℝ) (Real.sqrt 2 - 1) := by
      filter_upwards [ae_gaussMeasure_mem_unit] with x hx
      exact propext ⟨fun hm => ⟨hx.1, hm⟩, fun hm => hm.2⟩
    rw [measure_congr he, gaussMeasure_Ioo le_rfl (by linarith) (by linarith),
      show 1 + (Real.sqrt 2 - 1) = Real.sqrt 2 by ring,
      Real.log_sqrt (by norm_num), add_zero, Real.log_one, sub_zero,
      ENNReal.toReal_ofReal (by have := log_two_pos; positivity)]
    exact (div_eq_iff log_two_pos.ne').mpr (by ring)
  cases i with
  | true => exact ht
  | false =>
    change (gaussMeasure (cell true)ᶜ).toReal = _
    have hle : gaussMeasure (cell true) ≤ 1 := by
      simpa using (measure_mono (μ := gaussMeasure) (subset_univ (cell true)))
    rw [prob_compl_eq_one_sub (measurable_cell _), ENNReal.toReal_sub_of_le hle (by simp),
      ENNReal.toReal_one, ht]
    norm_num

def freq (A B : Set ℝ) (x y : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
    if gaussMap^[k] x ∈ A ∧ gaussMap^[k] y ∈ B then (1 : ℝ) else 0

theorem paired_sets {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ∀ᵐ z ∂(gaussMeasure.prod gaussMeasure),
      Tendsto (freq A B z.1 z.2) atTop
        (𝓝 ((gaussMeasure A).toReal * (gaussMeasure B).toReal)) := by
  have h := pointwise _ _ inferInstance _ ergodic_pair
    ((A ×ˢ B).indicator (fun _ => (1 : ℝ))) ((integrable_const _).indicator (ha.prod hb))
  have hi : ∫ x, (A ×ˢ B).indicator (fun _ => (1 : ℝ)) x ∂(gaussMeasure.prod gaussMeasure) =
      ((gaussMeasure.prod gaussMeasure) (A ×ˢ B)).toReal := integral_indicator_one (ha.prod hb)
  rw [hi, Measure.prod_prod, ENNReal.toReal_mul] at h
  filter_upwards [h] with z hz
  exact hz.congr (fun n => by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Prod.map_iterate, freq,
      Set.indicator, mem_prod]
    rfl)

abbrev phase := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)

theorem diagonal_matrix :
    ∀ᵐ x ∂phase, ∀ i j, Tendsto (freq (cell i) (cell j) x x)
      atTop (𝓝 (if i = j then 1 / 2 else 0)) := by
  apply volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
  refine ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ?_))
  let A := cell i ∩ cell j
  have hA : MeasurableSet A := (measurable_cell i).inter (measurable_cell j)
  have mass : (gaussMeasure A).toReal = if i = j then 1 / 2 else 0 := by
    by_cases he : i = j
    · simp [A, he, fair]
    have hempty : A = ∅ := by
      ext x
      cases i <;> cases j <;> simp_all only [A, cell, mem_inter_iff, mem_compl_iff,
        mem_empty_iff_false, not_true_eq_false] <;> tauto
    simp [hempty, he]
  have h := pointwise _ _ inferInstance _ ergodic_gaussMap (A.indicator (fun _ => (1 : ℝ)))
    ((integrable_const _).indicator hA)
  have hi : ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure =
      (gaussMeasure A).toReal := integral_indicator_one hA
  rw [hi, mass] at h
  filter_upwards [h] with x hx
  exact hx.congr (fun n => by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, freq, A, Set.indicator, mem_inter_iff])

theorem paired_tests {ι : Type*} [Countable ι] (A : ι → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) :
    ∀ᵐ z ∂(phase.prod phase), ∀ a b : ℕ, ∀ i j,
      Tendsto (freq (A i) (A j) (gaussMap^[a] z.1) (gaussMap^[b] z.2))
        atTop (𝓝 ((gaussMeasure (A i)).toReal * (gaussMeasure (A j)).toReal)) := by
  have ac := volume_restrict_absolutelyContinuous_gaussMeasure
  apply (ac.prod ac).ae_le
  refine ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b =>
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ?_))))
  have hp := (measurePreserving_gaussMap.iterate a).prod (measurePreserving_gaussMap.iterate b)
  exact hp.quasiMeasurePreserving.ae (paired_sets (hA i) (hA j))

theorem product_matrix :
    ∀ᵐ z ∂(phase.prod phase), ∀ a b : ℕ, ∀ i j,
      Tendsto (freq (cell i) (cell j) (gaussMap^[a] z.1) (gaussMap^[b] z.2))
        atTop (𝓝 (1 / 4)) := by
  simpa only [fair, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] using
    paired_tests cell measurable_cell

theorem paired_cylinders :
    ∀ᵐ z ∂(phase.prod phase), ∀ a b : ℕ, ∀ w v : List ℕ,
      Tendsto (freq (gaussCylinder w) (gaussCylinder v)
        (gaussMap^[a] z.1) (gaussMap^[b] z.2)) atTop
        (𝓝 ((gaussMeasure (gaussCylinder w)).toReal * (gaussMeasure (gaussCylinder v)).toReal)) :=
  paired_tests _ measurableSet_gaussCylinder

def block : List Bool → Set ℝ
  | [] => univ
  | i :: w => cell i ∩ gaussMap ⁻¹' block w

theorem measurable_block (w : List Bool) : MeasurableSet (block w) := by
  induction w with
  | nil => exact MeasurableSet.univ
  | cons i _ ih => exact (measurable_cell i).inter (measurable_gaussMap ih)

theorem paired_blocks :
    ∀ᵐ z ∂(phase.prod phase), ∀ a b : ℕ, ∀ w v : List Bool,
      Tendsto (freq (block w) (block v) (gaussMap^[a] z.1) (gaussMap^[b] z.2))
        atTop (𝓝 ((gaussMeasure (block w)).toReal * (gaussMeasure (block v)).toReal)) :=
  paired_tests _ measurable_block

theorem old_input_test : ∀ᵐ x ∂phase, x ∈ gaussCylinderTypicalSet :=
  ae_volume_gaussCylinderTypicalSet (pointwise ℝ)

end
end Tidal
