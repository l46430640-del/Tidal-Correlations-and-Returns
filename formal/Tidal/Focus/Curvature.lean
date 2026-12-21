import Tidal.Focus.Estimates
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical


/-- One-sided mean value argument at a free maximum. -/
theorem nonpositive {f g : ℝ → ℝ} {a : ℝ} (hf : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t)
    (h : IsLocalMax f 0) (hg : HasDerivAt g a 0) : a ≤ 0 := by
  have h₀ : g 0 = 0 := h.hasDerivAt_eq_zero hf.self_of_nhds
  by_contra! hv
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g t := by
    filter_upwards [(hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually
      (lt_mem_nhds hv),self_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field,h₀,sub_zero,sub_zero] at ht
    simpa using (lt_div_iff₀ (show 0 < t from ht')).mp ht
  obtain ⟨r,hr,hd⟩ := Metric.eventually_nhds_iff.mp (hf.and (show ∀ᶠ t in 𝓝 (0:ℝ), f t ≤ f 0 from h))
  obtain ⟨s,hs,hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min hr hs)
  have hh (x) (hx : x ∈ Icc (0:ℝ) t) := hd (y := x)
    (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]; exact hx.2.trans_lt (lt_min_iff.mp hu).1)
  obtain ⟨x,hx,h₁⟩ := exists_hasDerivAt_eq_slope f g ht
    (fun x hx => (hh x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hh x (Ioo_subset_Icc_self hx)).1)
  have h₂ : 0 < g x := hs' ⟨hx.1,hx.2.trans (lt_min_iff.mp hu).2⟩
  rw [h₁,sub_zero] at h₂
  exact h₂.not_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hh t (right_mem_Icc.mpr ht.le)).2) ht.le)

end
end Tidal.Focus
