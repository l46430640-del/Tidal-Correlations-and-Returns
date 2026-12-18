import Tidal.Scale.Supply

open Set Filter Topology Real
namespace Tidal.Solo
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Scale

variable {H : Set ℝ} {c r : ℝ}

/-- A short interval of admissible contrasts after two fixed translates. -/
def Room (H : Set ℝ) (c r : ℝ) := ∀ a b t : ℝ,
  0 < a → c*r/12 < b-a → b < t → t ≤ r →
    ∃ ε ∈ H, ε ∈ Ioo (t-b) (t-b+(b-a)/2) ∧ a+ε ∈ H ∧ b+ε ∈ H

theorem translate (h : RightFull H) (hc : 0 < c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Room H c r := by
  have ht : Tendsto (fun r => 2*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    have hu : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using hu.const_mul 2,by
      filter_upwards [self_mem_nhdsWithin] with r he
      exact mul_pos two_pos (show 0 < r from he)⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually (h.eventually_lt_const
    (show 0 < c/192 by positivity))] with r hr hm a b t ha hd hb ht'
  let B := Ioo 0 (2*r) ∩ Hᶜ
  have hp : 0 < r := hr
  have hq : volume B < ENNReal.ofReal (c*r/96) := by
    have he : volume B ≠ ∞ := ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_left)
    rw [← ENNReal.ofReal_toReal he,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith only [(div_lt_iff₀ (mul_pos two_pos hp)).mp hm]
  have hu : 0 < b-a := (show 0 < c*r/12 by positivity).trans hd
  by_contra! hn
  have hs : Ioo (t-b) (t-b+(b-a)/2) ⊆
      B ∪ (fun e => e+a) ⁻¹' B ∪ (fun e => e+b) ⁻¹' B := by
    intro ε he
    obtain ⟨hl,hh⟩ := he
    by_cases hε : ε ∈ H
    · by_cases h' : a+ε ∈ H
      · exact .inr ⟨⟨by linarith,by linarith⟩,by dsimp only; rw [add_comm]; exact hn ε hε ⟨hl,hh⟩ h'⟩
      exact .inl (.inr ⟨⟨by linarith,by linarith⟩,by dsimp only; rw [add_comm]; exact h'⟩)
    exact .inl (.inl ⟨⟨by linarith,by linarith⟩,hε⟩)
  have hh := (measure_mono (μ := volume) hs).trans
    ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
  rw [Real.volume_Ioo,add_sub_cancel_left,measure_preimage_add_right,
    measure_preimage_add_right] at hh
  have hx := hh.trans_lt (ENNReal.add_lt_add (ENNReal.add_lt_add hq hq) hq)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add
    (by positivity) (by positivity),ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hx
  linarith only [hx,hd,mul_pos hc hp]

end
end Tidal.Solo
