import Tidal.Weaver.Partial

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! A first-contact estimate using a single left tangent.
Neither the tangent nor the derivative bound is required
at points where the error exceeds the clipping radius. -/

variable {f g : ℝ → ℝ} {a b t : ℝ}

theorem left (hf : HasDerivAt f a t) (hg : HasDerivAt g b t)
    (he : f t = g t) (h : ∀ᶠ u in 𝓝[<] t, f u ≤ g u) : b ≤ a := by
  apply le_of_tendsto_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsLT_le_nhdsNE t))
    ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [self_mem_nhdsWithin,h] with u hu hv
  rw [slope_def_field,slope_def_field,he]
  exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr (le_of_lt hu)) (sub_le_sub hv le_rfl)

theorem touch (hf : HasDerivAt f a t) (hg : HasDerivAt g b t)
    (he : |f t| = g t) (h : ∀ᶠ u in 𝓝[<] t, |f u| ≤ g u) : b ≤ |a| := by
  rcases le_total 0 (f t) with h0|h0
  · rw [abs_of_nonneg h0] at he
    exact (left hf hg he (h.mono fun _ hu => (le_abs_self _).trans hu)).trans (le_abs_self _)
  rw [abs_of_nonpos h0] at he
  exact (left hf.neg hg he (h.mono fun _ hu => (neg_le_abs _).trans hu)).trans (neg_le_abs _)

theorem clipped {r : ℝ} (hf : ContinuousAt f t) (hg : HasDerivAt g b t)
    (h : ∀ᶠ u in 𝓝[<] t, min (f u) r ≤ g u ∧ g u < r) : f t ≤ g t := by
  apply le_of_tendsto_of_tendsto (b := 𝓝[<] t) (hf.mono_left nhdsWithin_le_nhds)
    (hg.continuousAt.mono_left nhdsWithin_le_nhds)
  exact h.mono fun u hu => (min_le_iff.mp hu.1).resolve_right hu.2.not_ge

end
end Tidal.Stability
