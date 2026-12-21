import Tidal.Assembly.Frugal

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open Spelling (peak_pos)
open scoped ENNReal

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {f : ℕ → ℕ → ℝ}

theorem Lag.allowFor (hg : N.Lag) {a : S} {U P : Set ℝ} {u α : ℝ}
    (hU : U ⊆ N.changes a) (hu : RightFull U) (hp : 0 ≤ u)
    (hs : ∀ L : ℕ, ∃ Q : Set ℝ,
      (∀ r ∈ Ioc (0:ℝ) (1/100000), volume (Ioo 0 r ∩ Q) ≤ ENNReal.ofReal (u*r)) ∧
      ∀ᶠ ε in 𝓝[U] 0, (N.positions a ε).1 ≤ (N.positions a ε).2+L →
      ε ∉ Q → ε ∈ P) (hα : 0 < α) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩ Pᶜ) ≤ ENNReal.ofReal ((u+α)*r) := by
  have hq := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 13/20) (by norm_num : (13/20:ℝ) < 1)).const_mul 19
  rw [mul_zero] at hq
  obtain ⟨j,hj⟩ := (hq.eventually_le_const (half_pos hα)).exists
  obtain ⟨Q,hQ,hP⟩ := hs (j+2)
  have hv := eventually_nhdsWithin_iff.mp hP
  obtain ⟨t,ht,ht'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hv.filter_mono nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,hu.eventually_le_const (half_pos hα),
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/100000)).filter_mono nhdsWithin_le_nhds]
    with r hr h₀ hd hrsmall
  have hr' : 0 < r := hr
  have h₁ : volume (Ioo 0 r ∩ Uᶜ) ≤ ENNReal.ofReal (α/2*r) := by
    have ht : volume (Ioo 0 r ∩ Uᶜ) ≠ ∞ := ne_top_of_le_ne_top
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
    rw [← ENNReal.ofReal_toReal ht]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hr').mp h₀)
  have h₂ := ((hg a).2 r hr' j).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hj hr'.le))
  have h₃ := hQ r ⟨hr',hrsmall.le⟩
  refine (measure_mono ?_).trans ((measure_union_le ..).trans
    (le_trans (add_le_add h₃ ((measure_union_le ..).trans (add_le_add h₂ h₁))) ?_))
  · rintro ε ⟨hi,hx⟩
    by_cases hy : ε ∈ U
    · have hh := hU hy
      by_cases hk : ε ∈ Q
      · exact .inl ⟨hi,hk⟩
      exact .inr (.inl ⟨hi,hh,le_of_not_gt fun hn => hx (ht' ⟨hi.1,hi.2.trans hd⟩ hy (by omega) hk)⟩)
    exact .inr (.inr ⟨hi,hy⟩)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem Lag.allow (hg : N.Lag) {a : S} {U P Q : Set ℝ} {u α : ℝ}
    (hU : U ⊆ N.changes a) (hu : RightFull U) (hp : 0 ≤ u)
    (hQ : ∀ r ∈ Ioc (0:ℝ) (1/100000), volume (Ioo 0 r ∩ Q) ≤ ENNReal.ofReal (u*r))
    (hP : ∀ L : ℕ, ∀ᶠ ε in 𝓝[U] 0, (N.positions a ε).1 ≤ (N.positions a ε).2+L →
      ε ∉ Q → ε ∈ P) (hα : 0 < α) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩ Pᶜ) ≤ ENNReal.ofReal ((u+α)*r) :=
  hg.allowFor hU hu hp (fun L => ⟨Q,hQ,hP L⟩) hα

/-- At fixed warning the loss bound is controlled by the largest
probability of a word with k ones, independently of its length. -/
theorem Aligned.refined (h : N.Aligned f) (hc : N.Precision) (hg : N.Lag)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) : N.Refined := by
  filter_upwards [Budget.pieces hf hs hm,ae_restrict_mem hm] with l hl he
  let a : S := ⟨l,he⟩
  obtain ⟨U,hU,_,hu,hp⟩ := hl _ (h.full a).1 (h.full a).2.2
  refine ⟨he,fun B η hη α hα k w hw b => ?_⟩
  refine hg.allow hU hu (by have := peak_pos k; positivity) (fun r hr => hc.tail hm a hr.1 k) ?_ hα
  intro L
  filter_upwards [self_mem_nhdsWithin,frugal hU hp B hη L w k hw b] with ε he ht hl hh
  have hc := hU he
  exact ⟨hc,(hg a).1 ε hc,ht hl (lt_of_not_ge fun hk => hh ⟨hc,hk⟩)⟩

end
end Tidal.Letter.Assembly
