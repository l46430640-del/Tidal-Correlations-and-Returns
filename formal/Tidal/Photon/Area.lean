import Tidal.Photon.Capture
import Tidal.Photon.Rescaling

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {U : Set Plane} {μ : Plane} (h : Travel o l)

/-- Test the image measure from both sides with compact sets. The
limiting map need not be invertible on the critical locus. -/
theorem plane_measure (c : ℝ) (u : unitInterval) (hu : MeasurableSet U)
    (hd : U ⊆ sector 0 μ) : volume (sheet h c u 0 μ ⁻¹' U) = volume U := by
  have hb : sheet h c u 0 μ ⁻¹' U ⊆ sector 0 μ :=
    fun q hq => (plane_live h c u 0 μ q).mp (hd hq)
  apply le_antisymm
  · rw [((sheet_measurable h c u 0 μ) hu).measure_eq_iSup_isCompact volume]
    refine iSup_le fun K => iSup_le fun hk => iSup_le fun hc => ?_
    by_contra! hlt
    obtain ⟨V,hv,ho,he⟩ := U.exists_isOpen_lt_of_lt _ hlt
    obtain ⟨b,ha,hf⟩ := (eventually_mem_nhdsWithin.and (forward h hc ho (hk.trans hb)
      (show MapsTo (sheet h c u 0 μ) K V from fun _ hx => hv (hk hx)))).exists
    apply he.not_ge
    exact (measure_mono hf).trans_eq ((sheet_massive h c u ha μ).measure_preimage
      ho.measurableSet.nullMeasurableSet)
  rw [hu.measure_eq_iSup_isCompact volume]
  refine iSup_le fun K => iSup_le fun hk => iSup_le fun hc => ?_
  by_contra! hlt
  obtain ⟨V,hv,ho,he⟩ := (sheet h c u 0 μ ⁻¹' U).exists_isOpen_lt_of_lt _ hlt
  obtain ⟨b,ha,hf⟩ := (eventually_mem_nhdsWithin.and
    (backward h hc ho (hk.trans hd) ((preimage_mono hk).trans hv))).exists
  exact he.not_ge (((sheet_massive h c u ha μ).measure_preimage
    hc.measurableSet.nullMeasurableSet).symm.le.trans (measure_mono hf))

theorem area (c : ℝ) (u : unitInterval) (a : ℝ) (μ : Plane) :
    MeasurePreserving (sheet h c u a μ) volume volume := by
  by_cases ha : a = 0
  case neg => exact sheet_massive h c u ha μ
  subst a
  have hm := sheet_measurable h c u 0 μ
  have hd := (sector_open 0 μ).measurableSet
  refine ⟨hm,Measure.ext fun S hs => ?_⟩
  have he : sheet h c u 0 μ ⁻¹' (S \ sector 0 μ) = S \ sector 0 μ := by
    ext q
    by_cases hq : q ∈ sector 0 μ
    · simp [hq,plane_live]
    simp only [mem_preimage,plane_fixed h c u hq]
  rw [Measure.map_apply hm hs,← inter_union_sdiff S (sector 0 μ),preimage_union,
    measure_union (disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)) (hm (hs.diff hd)),
    measure_union (disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)) (hs.diff hd),
    plane_measure h c u (hs.inter hd) inter_subset_right,he]

end
end Tidal.Photon
