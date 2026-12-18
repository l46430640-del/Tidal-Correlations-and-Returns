import Tidal.Alternation.Pair

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation Subsequence
open Deviation (mbit bit median)
open Fresh (spell)
open scoped Classical

variable {t x : ℝ} {A : Set ℝ}

private theorem compare {f g : ℕ → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b)
    (h : f 0 + f 1 ≤ g 0 + g 1) (h' : ∀ j, 2 ≤ j → f j ≤ g j) : a ≤ b := by
  have hs (F : ℕ → ℝ) (v : ℝ) (hv : HasSum F v) :
      HasSum (fun i => F (i+2)) (v-(F 0+F 1)) := by
    apply (hasSum_nat_add_iff 2).mpr
    simpa [Finset.sum_range_succ] using hv
  linarith only [h,hasSum_le (fun i => h' (i+2) (by omega)) (hs f a hf) (hs g b hg)]

private theorem restrict {f : ℝ → ℝ} (ha : MeasurableSet A) (h : Test f) :
    Test (A.indicator f) := by
  refine ⟨h.meas.indicator ha,fun y hy => ?_⟩
  by_cases he : y ∈ A
  · rw [indicator_of_mem he]
    exact h.unit hy
  simp [he,I]

private theorem order (ht : t ∈ I) (hx : x ∈ J) (hn : x ≠ median)
    (ha : MeasurableSet A) (hc : ∀ y z, Alike y z → (y ∈ A ↔ z ∈ A)) :
    P (A.indicator (adjacent t)) x ≤ P (A.indicator (separate t)) x := by
  have hi := Ioo_subset_Icc_self hx
  have hf := pushed (test ht) true
  have hv (j) (h : bit (branch j x) = true ∨ 1/2 ≤ branch j x) :
      weight j x * A.indicator (adjacent t) (branch j x) ≤
      weight j x * A.indicator (separate t) (branch j x) := by
    apply mul_le_mul_of_nonneg_left _ (positive hi j).le
    by_cases he : branch j x ∈ A
    · simp only [indicator_of_mem he,single ht (branch_open hx _) h]
    simp [he]
  apply compare ((restrict ha (pushed hf true)).sum hi) ((restrict ha (pushed (pushed hf false) true)).sum hi)
  · rcases lt_or_gt_of_ne hn with h|h
    · have he := hc (branch 0 x) (branch 1 x) ⟨by
        rw [(false_branch hx _).mpr (.inl rfl),(false_branch hx _).mpr (.inr ⟨rfl,h.le⟩)],
        by rw [branch_gauss hx,branch_gauss hx]⟩
      by_cases ha : branch 1 x ∈ A
      · simpa [indicator,he,ha,adjacent,separate] using both ht hx h
      simp [indicator,he,ha]
    refine add_le_add (hv 0 (.inr ?_)) (hv 1 (.inl ?_))
    · have := hx.1
      norm_num [branch,gaussInv]
      field_simp
      linarith [hx.2]
    rw [yes_branch hx,firstYes,if_neg h.not_ge]
  intro j hj
  apply hv j
  left
  rw [yes_branch hx,firstYes]
  split <;> omega

theorem prefer (ht : t ∈ I) (u : ℕ → Bool) (n : ℕ) :
    score t (prepend true (prepend true (spell u n))) ≤
      score t (prepend true (prepend false (prepend true (spell u n)))) := by
  let A := spell u n
  have ha := Fresh.measurable_spell u n
  have hf := pushed (test ht) true
  have h1 := restrict ha (pushed hf true)
  have h2 := restrict ha (pushed (pushed hf false) true)
  rw [score,score,move (test ht) _ (measurable _ ha),move hf _ ha,
    move (test ht) _ (measurable _ (measurable _ ha)),move hf _ (measurable _ ha),
    move (pushed hf false) _ ha,← integral_indicator ha,← integral_indicator ha,
    ← Mixing.stationary h1 1,← Mixing.stationary h2 1]
  refine integral_mono_ae h1.image.integrable h2.image.integrable ?_
  have hn : ∀ᵐ x ∂γ, x ≠ median := by simp [ae_iff]
  filter_upwards [ae_gaussMeasure_mem_unit,hn] with x hx hn
  exact order ht hx hn ha (Fresh.alike _ _)

end
end Tidal.Alternation
