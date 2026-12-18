import Tidal.Fan.Access

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)

variable {D E : Set ℝ} {f : ℝ → ℝ} {l : ℝ}

theorem full_inter (h : RightFull D) (h' : RightFull E) : RightFull (D ∩ E) := by
  rw [← sdiff_compl]
  exact right_remove h h'

theorem full_band (h : RightFull D) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ ε ∈ D, ε ∈ Ioo (r/2) r := by
  filter_upwards [self_mem_nhdsWithin,h.eventually_lt_const (by norm_num : (0:ℝ)<1/2)]
    with r hr he
  have hp : 0 < r := hr
  by_contra! hd
  have ht : Ioo (r/2) r ⊆ Ioo 0 r ∩ Dᶜ := fun ε hε =>
    ⟨⟨(half_pos hp).trans hε.1,hε.2⟩,fun hx => hd ε hx hε⟩
  have hu := measureReal_mono (μ := volume) ht
    (ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_left))
  rw [Real.volume_real_Ioo,max_eq_left (by linarith),measureReal_def] at hu
  rw [div_lt_iff₀ hp] at he
  linarith only [hu,he]

/-- Apply the pointwise assertion on the full set of right density points. -/
theorem orientation (h : Echo.Uniform E f) (he : MeasurableSet E) :
    ∀ᵐ l ∂volume.restrict E, ∃ σ, Sign σ ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), l+ε ∈ E → 0 < σ*(f (l+ε)-f l) := by
  filter_upwards [right_fibres (P := fun _ _ => True) he (by simp)] with l hl
  obtain ⟨hl,D,_,_,hd,ht⟩ := hl
  obtain ⟨σ,hs,ho,_⟩ := Fan.access h hl hd fun ε hε => (ht ε hε).1
  exact ⟨σ,hs,ho⟩

end
end Tidal.Streak
