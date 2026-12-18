import Mathlib.MeasureTheory.Measure.Support
import Tidal.Echo.Dense

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped Classical ENNReal

/-- Remove only a null set, so all the relative open intervals
encountered by the category argument have positive length. -/
theorem support {A : Set ℝ} (hk : IsCompact A) :
    ∃ E ⊆ A, IsCompact E ∧ volume E = volume A ∧ Thick E := by
  let E := (volume.restrict A).support
  have hs : E ⊆ A := Measure.support_subset_of_isClosed hk.isClosed
    (ae_restrict_mem hk.measurableSet)
  have he : A =ᵐ[volume] E := by
    have ht : ∀ᵐ x ∂volume.restrict A, x ∈ E := Measure.support_mem_ae
    filter_upwards [(ae_restrict_iff' hk.measurableSet).mp ht] with x hx
    exact propext ⟨hx,fun h => hs h⟩
  refine ⟨E,hs,hk.of_isClosed_subset Measure.isClosed_support hs,(measure_congr he).symm,?_⟩
  intro x hx a b hu
  have ht := (Measure.mem_support_iff_forall x).mp hx _ (isOpen_Ioo.mem_nhds hu)
  rwa [← Measure.restrict_apply measurableSet_Ioo,← Measure.restrict_congr_set he]

end
end Tidal.Echo
