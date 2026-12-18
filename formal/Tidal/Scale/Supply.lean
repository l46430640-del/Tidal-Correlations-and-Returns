import Tidal.Scale.Chart
import Tidal.Streak.Direction
import Tidal.Section.Volume

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {A σ l δ : ℝ} {E H : Set ℝ} {f : ℝ → ℝ}

structure Supply (A σ l : ℝ) (E H : Set ℝ) (f : ℝ → ℝ) : Prop where
  chart : Calibrated A σ E f
  base : l ∈ E
  full : RightFull H
  allowed : ∀ ε ∈ H, l+ε ∈ E

namespace Supply

theorem point (h : Supply A σ l E H f) : Point (f l) := (h.chart.2.2 _ h.base).1

theorem extend (h : Supply A σ l E H f) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∀ a b, |F a-F b| ≤ 6*|a-b|) ∧
      F 0 = f l ∧ (∀ t ∈ H, F t = f (l+t)) ∧
      ∀ t ∈ H, 0 < t → t ≤ σ*(F t-f l) := by
  have hf : LipschitzOnWith (6:ℝ).toNNReal f E := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by norm_num)]
    exact (h.chart.bounds hb ha).2
  obtain ⟨F,hF,hg⟩ := hf.extend_real
  refine ⟨fun a => F (l+a),hF.continuous.comp (continuous_const.add continuous_id),?_,
    by simpa using (hg h.base).symm,fun t ht => (hg (h.allowed t ht)).symm,?_⟩
  · intro a b
    have hm := hF.dist_le_mul (l+a) (l+b)
    rwa [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by norm_num),add_sub_add_left_eq_sub] at hm
  intro t ht hp
  dsimp only
  rw [← hg (h.allowed t ht)]
  have hh := (h.chart.bounds h.base (h.allowed t ht)).1
  rw [add_sub_cancel_left,abs_of_pos hp] at hh
  have hs := h.chart.oriented h.base (h.allowed t ht) (by linarith)
  rcases h.chart.1 with rfl|rfl
  · rw [one_mul] at hs ⊢
    rw [abs_of_pos hs] at hh
    linarith
  rw [neg_one_mul] at hs ⊢
  rw [abs_of_neg (by linarith)] at hh
  linarith

end Supply

def Reached (f : ℝ → ℝ) (l δ : ℝ) (H : Set ℝ) (y : ℝ) :=
  ∃ ε ∈ H, ε ∈ Ioo 0 δ ∧ f (l+ε) = y

/-- On the accessible side only o(r) of the interval is missed, even
after imposing an arbitrary restriction of right density one on the steps. -/
theorem Supply.interval (h : Supply A σ l E H f) (hδ : 0 < δ) {c : ℝ≥0∞} (hc : 0 < c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ B : Set ℝ, MeasurableSet B ∧ volume B < c * ENNReal.ofReal r ∧
      ∀ y, σ*(y-f l) ∈ Icc 0 r → y ∉ B → Reached f l δ H y := by
  obtain ⟨d,_,hd,hd'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
  have hp := ENNReal.ofReal_pos.mp hd
  have hr : Tendsto (fun r => 2*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_mul 2,
      by filter_upwards [self_mem_nhdsWithin] with r he; exact mul_pos two_pos (show 0 < r from he)⟩
  obtain ⟨F,hF,hL,h₀,hv,hs⟩ := h.extend
  filter_upwards [self_mem_nhdsWithin,hr.eventually (Streak.full_band h.full),
    hr.eventually ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds),
    hr.eventually (h.full.eventually_lt_const (show 0 < d/12 by positivity))] with r hr ht hr' hm
  have hv' : 0 < r := hr
  let J := Ioo 0 (2*r) ∩ Hᶜ
  let B := {f l} ∪ F '' J
  refine ⟨toMeasurable volume B,measurableSet_toMeasurable _ _,?_,?_⟩
  · have hJ : volume J ≠ ∞ := ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact
      ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
    have he := (div_lt_iff₀ (mul_pos two_pos hv')).mp hm
    rw [measure_toMeasurable]
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    rw [measure_singleton,zero_add]
    apply lt_of_le_of_lt (Section.length_upper (by norm_num : (0:ℝ) ≤ 6)
      (S := J) (f := F) fun x _ y _ => hL x y)
    apply lt_of_lt_of_le _ (mul_le_mul_left hd'.le _)
    rw [← ENNReal.ofReal_toReal hJ,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
      ← ENNReal.ofReal_mul hp.le,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith only [he]
  intro y hy hB
  obtain ⟨t,ht,ha,hb⟩ := ht
  have hrt : r < t := by linarith
  have hpt := hv'.trans hrt
  have hg : Continuous (fun u => σ*(F u-f l)) :=
    continuous_const.mul (hF.sub continuous_const)
  obtain ⟨s,⟨h₁,h₂⟩,he⟩ := intermediate_value_Icc hpt.le hg.continuousOn
    (show σ*(y-f l) ∈ Icc (σ*(F 0-f l)) (σ*(F t-f l)) from
      ⟨by simpa only [h₀,sub_self,mul_zero] using hy.1,hy.2.trans (hrt.le.trans (hs t ht hpt))⟩)
  have he' : F s = y := by
    change σ*(F s-f l) = _ at he
    rcases h.chart.1 with rfl|rfl <;> linarith
  have hbn : y ∉ B := fun hi => hB (subset_toMeasurable _ _ hi)
  have hps : 0 < s := lt_of_le_of_ne h₁ fun h' => hbn (.inl (by rw [← he',← h',h₀]; rfl))
  have ht' : s < 2*r := h₂.trans_lt hb
  have hh : s ∈ H := by
    by_contra hu
    exact hbn (.inr ⟨s,⟨⟨hps,ht'⟩,hu⟩,he'⟩)
  exact ⟨s,hh,⟨hps,ht'.trans hr'⟩,(hv _ hh).symm.trans he'⟩

end
end Tidal.Scale
