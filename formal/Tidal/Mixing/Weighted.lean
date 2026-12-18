import Tidal.Mixing.Mix
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter Topology Real
namespace Tidal.Mixing
noncomputable section
open BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! Extend the interval bound to a nonnegative later weight. -/

open Deviation

variable {s : Set ℝ} {A : Set Pair} {w : ℝ → ℝ}

theorem domination (hs : OrdConnected s) (hi : s ⊆ I) (n : ℕ) :
    (γ.restrict s).map (gaussMap^[n]) ≤ ENNReal.ofReal (γ.real s+5*decay n) • γ := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.map_apply (measurable_gaussMap.iterate n) hB,Measure.restrict_apply
    ((measurable_gaussMap.iterate n) hB),inter_comm,Measure.smul_apply,smul_eq_mul]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  have hd := decay_pos n
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  exact interval hs hi hB n

theorem weighted (hs : OrdConnected s) (hi : s ⊆ I) (hw : Measurable w)
    (hu : ∀ x, w x ∈ I) (n : ℕ) :
    ∫ x in s, w (gaussMap^[n] x) ∂γ ≤ (γ.real s+5*decay n) * ∫ x, w x ∂γ := by
  have h : Test w := ⟨hw,fun _ _ => hu _⟩
  have ht := integral_mono_measure (domination hs hi n) (.of_forall fun x => (hu x).1)
    (h.integrable.smul_measure ENNReal.ofReal_ne_top)
  have hd := decay_pos n
  rwa [integral_map (measurable_gaussMap.iterate n).aemeasurable hw.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at ht

def row (A : Set Pair) (x : ℝ) := γ.real (Prod.mk x ⁻¹' A)
def column (A : Set Pair) (y : ℝ) := γ.real ((fun x => (x,y)) ⁻¹' A)

theorem row_meas (hA : MeasurableSet A) : Measurable (row A) :=
  (measurable_measure_prodMk_left (ν := γ) hA).ennreal_toReal

theorem row_mem (A : Set Pair) (x : ℝ) : row A x ∈ I := ⟨measureReal_nonneg,measureReal_le_one⟩
theorem col_mem (A : Set Pair) (x : ℝ) : column A x ∈ I := ⟨measureReal_nonneg,measureReal_le_one⟩

theorem row_int (hA : MeasurableSet A) : Integrable (row A) γ :=
  Test.integrable ⟨row_meas hA,fun _ _ => row_mem ..⟩

theorem col_int (hA : MeasurableSet A) : Integrable (column A) γ :=
  Test.integrable ⟨(measurable_measure_prodMk_right (μ := γ) hA).ennreal_toReal,
    fun _ _ => col_mem ..⟩

theorem slice (hA : MeasurableSet A) :
    (∫ x, row A x ∂γ) = invariant.real A := by
  rw [← integral_indicator_one hA,integral_prod _
    ((integrable_const _).indicator hA)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact (integral_indicator_one (μ := γ) (measurable_prodMk_left hA)).symm

theorem flip (hA : MeasurableSet A) :
    (∫ y, column A y ∂γ) = invariant.real A := by
  rw [← integral_indicator_one hA,integral_prod_symm _
    ((integrable_const _).indicator hA)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact (integral_indicator_one (μ := γ) (measurable_prodMk_right hA)).symm

end
end Tidal.Mixing
