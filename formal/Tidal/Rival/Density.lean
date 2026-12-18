import Tidal.Rival.Jump
import Tidal.Resolution.Density

open Set Filter Topology Real
namespace Tidal.Rival
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped ENNReal
open Metric (closedBall mem_closedBall)

variable {x a b : ℝ} {A : Set ℝ} {i : ℕ}

theorem shrinking (x : ℝ) : Tendsto (width x) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    ((Resolution.denom_top x).comp (tendsto_add_atTop_nat 1))).const_div_atTop 1,
    .of_forall (width_pos x)⟩

theorem target (x : ℝ) (i : ℕ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ l u, width x i/4*(b-a) ≤ u-l ∧ Ioo l u ⊆ branch x (i+1) '' Ioo a b := by
  have h := secant x (i+1) ha hb hab
  have ht := mul_le_mul_of_nonneg_right (show width x i/4 ≤ len x (i+1)/2 by
    linarith only [(comparable x i).1]) (sub_nonneg.mpr hab.le)
  have hv := continuous_branch x (i+1) (b := b) ha
  rcases neg_one_pow_eq_or ℝ (i+1) with he|he <;> rw [he] at h
  · exact ⟨_,_,by linarith only [ht,h],intermediate_value_Ioo hab.le hv⟩
  exact ⟨_,_,by linarith only [ht,h],intermediate_value_Ioo' hab.le hv⟩

theorem contains (hx : Point x) (i : ℕ) :
    branch x (i+1) '' Ioo (0:ℝ) 1 ⊆ closedBall x (width x i) := by
  rintro _ ⟨v,hv,rfl⟩
  rw [mem_closedBall,Real.dist_eq,abs_sub_comm,width,
    le_div_iff₀ (sq_pos_of_pos (Q_pos _ _))]
  refine (Scale.coarse hx (n := i+1) rfl hv rfl).1.trans ?_
  have hu := (hx.iter (i+1)).1
  rw [abs_le]
  constructor <;> linarith only [hv.1,hv.2,hu.1,hu.2]

def Reaches (A : Set ℝ) (x : ℝ) :=
  ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a < b → ∀ᶠ i in atTop,
    ∃ z ∈ A, Agree (i+1) x z ∧ gaussMap^[i+1] z ∈ Ioo a b

/-- At almost every point, every fixed open window of tails is
represented in the set at all sufficiently large depths. No joint
measurability of a base-dependent choice of steps is required. -/
theorem reaches (hA : ∀ z ∈ A, Point z) : ∀ᵐ x ∂phase, x ∈ A → Reaches A x := by
  let B := toMeasurable volume A
  have hd := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume
    (measurableSet_toMeasurable volume A).compl
  filter_upwards [ae_restrict_of_ae hd] with x hh hx a b ha hb hab
  have hm : x ∈ B := subset_toMeasurable _ _ hx
  rw [Set.indicator_of_notMem (not_not.mpr hm : x ∉ Bᶜ)] at hh
  have hp := sub_pos.mpr hab
  have hδ : (0:ℝ≥0∞) < ENNReal.ofReal ((b-a)/8) := by positivity
  filter_upwards [(hh.comp (shrinking x)).eventually_lt_const hδ] with i hi
  obtain ⟨l,u,hl,hb'⟩ := target x i ha hb hab
  have hs : Ioo l u ⊆ closedBall x (width x i) :=
    hb'.trans ((image_mono (Ioo_subset_Ioo ha hb)).trans (contains (hA x hx) i))
  by_cases he : (A ∩ Ioo l u).Nonempty
  · obtain ⟨z,hz,hu⟩ := he
    obtain ⟨v,hv,hv'⟩ := hb' hu
    obtain ⟨hq,heq⟩ := Scale.common_prefix (hA z hz) (Ioo_subset_Ioo ha hb hv) hv'.symm
    exact ⟨z,hz,hq,heq.symm ▸ hv⟩
  have hn : volume (B ∩ Ioo l u) = 0 := by
    rw [Measure.measure_toMeasurable_inter_of_sFinite measurableSet_Ioo,
      not_nonempty_iff_eq_empty.mp he,measure_empty]
  have hf : Ioo l u ⊆ (B ∩ Ioo l u) ∪ (Bᶜ ∩ closedBall x (width x i)) := by
    intro z hz
    by_cases h : z ∈ B
    · exact .inl ⟨h,hz⟩
    exact .inr ⟨h,hs hz⟩
  have ht := (measure_mono (μ := volume) hf).trans (measure_union_le _ _)
  rw [hn,zero_add,Real.volume_Ioo] at ht
  have hw := width_pos x i
  have h₁ : volume (closedBall x (width x i)) ≠ 0 := by rw [Real.volume_closedBall]; positivity
  have h₂ : volume (closedBall x (width x i)) ≠ ⊤ := by rw [Real.volume_closedBall]; finiteness
  exfalso
  apply ((ENNReal.div_lt_iff (.inl h₁) (.inl h₂)).mp hi).not_ge
  refine le_trans ?_ ht
  rw [Real.volume_closedBall,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hl])

end
end Tidal.Rival
