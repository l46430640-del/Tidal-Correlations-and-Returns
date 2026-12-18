import Tidal.Trim.Scale

open Set Filter Topology Real
namespace Tidal.Trim
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Watch Crossover
open scoped ENNReal Classical

/-! A companion record witnesses the lower limit of each
untrimmed record, without another subsequence estimate. -/

def Individual (x : ℝ) := ∃ y, Law (x,y)

theorem individual : ∀ᵐ x ∂phase, Individual x := by
  filter_upwards [Measure.ae_ae_of_ae_prod law] with x hx
  exact hx.exists

variable {x : ℝ} {F : ℝ → ℝ} {n : ℝ → ℕ}

theorem Individual.raw_law (hx : Individual x) (hf : Counts x F) :
    (∀ c < strength, ∀ᶠ s in atTop, c < F s/scale s) ∧
    (∀ c > strength, ∃ᶠ s in atTop, F s/scale s < c) ∧
    (∀ C : ℝ, ∃ᶠ s in atTop, C < F s/scale s) := by
  obtain ⟨y,hy⟩ := hx
  have ⟨k,K,hk,_⟩ := hf
  have hg := hk.complete y
  have hm := hy.minimum hf hg
  refine ⟨fun c hc => ?_,fun c hc => ?_,fun C => ?_⟩
  · filter_upwards [hm.eventually_const_lt hc,eventually_gt_atTop 1] with s hs he
    exact hs.trans_le (div_le_div_of_nonneg_right (min_le_left ..) (scale_pos he).le)
  · apply (hy.symm.often hg hf 1).mp
    filter_upwards [hm.eventually_lt_const hc] with s hs ht
    rw [one_mul] at ht
    rwa [min_eq_left ht.le] at hs
  apply (hf.burst hy.fst C).mp
  filter_upwards [eventually_gt_atTop 1] with s hs hC
  exact (lt_div_iff₀ (scale_pos hs)).mpr hC

def partialRest (x : ℝ) (j : ℕ) (a : ℝ) := raw x j + a - max (peak x j:ℝ) a

theorem between_rest (x : ℝ) (j : ℕ) {a : ℝ} (ha : a ∈ Icc 0 (digit x j:ℝ)) :
    partialRest x j a ∈ Icc (rest x j) (rest x (j+1)) := by
  have he : partialRest x j a = rest x j + min (peak x j:ℝ) a := by
    unfold partialRest rest
    linarith only [min_add_max (peak x j:ℝ) a]
  rw [he,rest_succ]
  exact ⟨le_add_of_nonneg_right (le_min (Nat.cast_nonneg _) ha.1),
    add_le_add le_rfl (min_le_min le_rfl ha.2)⟩

theorem Individual.partial (hx : Individual x) (hn : Rate n) {a : ℝ → ℝ}
    (ha : ∀ᶠ s in atTop, a s ∈ Icc 0 (digit x (n s):ℝ)) :
    Tendsto (fun s => partialRest x (n s) (a s)/scale s) atTop (𝓝 strength) := by
  obtain ⟨y,hy⟩ := hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hn.normal hy.restFst)
    (hn.succ.normal hy.restFst)
  · filter_upwards [ha,eventually_gt_atTop 1] with s hs ht
    exact div_le_div_of_nonneg_right (between_rest _ _ hs).1 (scale_pos ht).le
  filter_upwards [ha,eventually_gt_atTop 1] with s hs ht
  exact div_le_div_of_nonneg_right (between_rest _ _ hs).2 (scale_pos ht).le

theorem Individual.dominant (hx : Individual x) (C : ℝ) :
    ∃ᶠ i in atTop, C * raw x i < digit x i := by
  obtain ⟨y,hy⟩ := hx
  let B := max 0 C
  have hp : 0 ≤ B := le_max_left ..
  have ht := hy.restFst.eventually_lt_const (lt_add_one _)
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨j,hj,h1,h2,h3⟩ := ((hy.fst ((B+1)*(density+1)+1)).and_eventually
    (ht.and ((eventually_gt_atTop 1).and (factor_top.eventually (eventually_gt_atTop
      (raw x N)))))).exists
  obtain ⟨i,hi,he⟩ := attained x (one_pos.trans h2)
  rw [div_lt_iff₀ (nLarge h2)] at h1
  have hs := mul_lt_mul_of_pos_left h1 (show 0 < B+1 by positivity)
  have hr : raw x i ≤ rest x j := by
    have h := raw_mono x (show i+1 ≤ j from hi)
    rw [raw_succ] at h
    rw [rest,he]
    exact le_sub_iff_add_le.mpr h
  have h4 : B * rest x j + raw x N < digit x i := by
    change (B+1) * rest x j < _ at hs
    change _ < raw x j at hj
    unfold rest at hs ⊢
    rw [he] at hs ⊢
    linarith only [hs,hj,h3]
  refine ⟨i,?_,?_⟩
  · by_contra! h
    have hh := raw_mono x h
    rw [raw_succ] at hh
    linarith only [hh,h4,mul_nonneg hp (rest_nonneg x j),show 0 ≤ raw x i by unfold raw; positivity]
  exact lt_of_le_of_lt ((mul_le_mul (le_max_right ..) hr (by unfold raw; positivity) hp).trans
    (le_add_of_nonneg_right (by unfold raw; positivity))) h4

end
end Tidal.Trim
