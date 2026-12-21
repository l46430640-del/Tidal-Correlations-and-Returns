import Tidal.Mosaic.Outcomes

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prescription
noncomputable section
open scoped NNReal

open Real Mosaic
open scoped ENNReal
variable {P x y z κ θ ε w r d : ℝ} {f : ℝ → ℝ} {S U K J : Set ℝ} {e : ℝ≥0∞}
  {N : ℕ} {i j : Fin N}

theorem smaller (ht : volume (S \ U) ≤ e/2) (hu : volume (U \ K) ≤ e/2) :
    volume (S \ K) ≤ e := by
  have h : S \ K ⊆ S \ U ∪ U \ K := by
    intro x hx
    by_cases hh : x ∈ U
    · exact Or.inr ⟨hh,hx.2⟩
    exact Or.inl ⟨hx.1,hh⟩
  exact (measure_mono h).trans ((measure_union_le _ _).trans ((add_le_add ht hu).trans_eq
    (ENNReal.add_halves _)))

/-- One compact set handles unbounded targets and the optional radial
region together. Outer regularity is used just once per basis element. -/
theorem lusin (hm : MeasurableSet S) (hs : volume S ≠ ⊤) (hf : Measurable f)
    (he : e ≠ 0) :
    ∃ K ⊆ S, IsCompact K ∧ ContinuousOn f K ∧ volume (S \ K) ≤ e := by
  let I := ↥(TopologicalSpace.countableBasis ℝ)
  let : Countable I := countable_coe_iff.mpr (TopologicalSpace.countable_countableBasis ℝ)
  have hb := TopologicalSpace.isBasis_countableBasis ℝ
  obtain ⟨δ,hδ,hd⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos he).ne' I
  let A (i : I) := S ∩ f ⁻¹' (i : Set ℝ)
  have ha (i : I) : MeasurableSet (A i) := hm.inter (hf (hb.isOpen i.2).measurableSet)
  choose V hV hv _ hu using fun i => (ha i).exists_isOpen_sdiff_lt
    ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hs)).ne (hδ i).ne'
  let D := ⋃ i, V i \ A i
  have hm' : MeasurableSet (S \ D) := hm.diff (MeasurableSet.iUnion fun i =>
    (hv i).measurableSet.diff (ha i))
  obtain ⟨K,hK,hc,hk⟩ := hm'.exists_isCompact_sdiff_lt
    ((measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hs)).ne (ENNReal.half_pos he).ne'
  refine ⟨K,hK.trans sdiff_subset,hc,?_,smaller ?_ hk.le⟩
  · intro x hx
    apply tendsto_def.mpr
    intro B hB
    obtain ⟨b,hb',h₀,h₁⟩ := hb.mem_nhds_iff.mp hB
    let i : I := ⟨b,hb'⟩
    have hi := (hv i).mem_nhds (hV i ⟨(hK hx).1,h₀⟩)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hi,self_mem_nhdsWithin] with y hy hk'
    have hy' : y ∈ A i := by
      by_contra hn
      exact (hK hk').2 (mem_iUnion.mpr ⟨i,hy,hn⟩)
    exact h₁ hy'.2
  · have h : S \ (S \ D) ⊆ D := by
      intro x hx
      exact of_not_not (fun hu => hx.2 ⟨hx.1,hu⟩)
    exact (measure_mono h).trans ((measure_iUnion_le _).trans
      ((ENNReal.tsum_le_tsum fun i => (hu i).le).trans hd.le))

theorem almost (hm : MeasurableSet S) (hs : volume S ≠ ⊤) (hf : AEMeasurable f volume)
    (he : e ≠ 0) :
    ∃ K ⊆ S, IsCompact K ∧ ContinuousOn f K ∧ volume (S \ K) ≤ e := by
  obtain ⟨D,hD,hd,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  obtain ⟨K,hK,hc,hk,hb⟩ := lusin (hm.diff hd)
    ((measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hs)).ne hf.measurable_mk
    (ENNReal.half_pos he).ne'
  refine ⟨K,hK.trans sdiff_subset,hc,hk.congr (fun _ hx => ?_),smaller ?_ hb⟩
  · exact of_not_not fun hn => (hK hx).2 (hD hn)
  exact (measure_mono (t := D) (fun _ hx =>
    of_not_not fun hu => hx.2 ⟨hx.1,hu⟩)).trans (h₀.trans_le bot_le)

def good (κ θ : ℝ) := {x : ℝ | sin (θ+exp κ*x) ≠ 0}

theorem open_good (κ θ : ℝ) : IsOpen (good κ θ) :=
  isOpen_ne_fun (by fun_prop) continuous_const

theorem poles (κ θ : ℝ) : volume (good κ θ)ᶜ = 0 := by
  have h : (good κ θ)ᶜ ⊆ range (fun n : ℤ => (n*π-θ)/exp κ) := by
    intro x hx
    obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp (not_not.mp hx)
    exact ⟨n,by rw [div_eq_iff (exp_pos _).ne',hn]; ring⟩
  exact measure_mono_null h ((countable_range _).measure_zero volume)

end
end Tidal.Prescription
