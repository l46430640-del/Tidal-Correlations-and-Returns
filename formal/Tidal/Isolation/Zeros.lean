import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set Filter Topology Metric
namespace Tidal.Isolation
noncomputable section
open scoped NNReal

open scoped Classical ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {x : ℝ → E} [CompleteSpace E]

theorem extension (h : ContDiffOn ℝ ω x (Ici 0)) :
    ∃ y, EqOn x y (Ici 0) ∧ AnalyticOnNhd ℝ y (Ici 0) := by
  obtain ⟨y,_,hy,ha⟩ := (h _ self_mem_Ici).analyticWithinAt.exists_analyticAt
  have he : EqOn x y (Ici 0) := hy.mono (subset_insert ..)
  refine ⟨y,he,fun t ht => ?_⟩
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl|hp
  · exact ha
  have hm := Ici_mem_nhds hp
  exact (h.contDiffAt hm).analyticAt.congr (eventuallyEq_of_mem hm he)

theorem finite (h : ContDiffOn ℝ ω x (Ici 0)) (hn : ∃ t ≥ 0, x t ≠ 0)
    (T : ℝ) : {t ∈ Icc 0 T | x t = 0}.Finite := by
  obtain ⟨y,he,hy⟩ := extension h
  rcases hy.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Ici with h0|hu
  · obtain ⟨t,ht,hv⟩ := hn
    exact (hv ((he ht).trans (h0 ht))).elim
  have hm : {t | y t ≠ 0} ∈ codiscreteWithin (Icc 0 T) :=
    codiscreteWithin_mono Icc_subset_Ici_self hu
  apply (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hm).subset
  exact fun _ ht => ⟨ht.1,fun hne => hne ((he ht.1.1).symm.trans ht.2)⟩

end
end Tidal.Isolation
