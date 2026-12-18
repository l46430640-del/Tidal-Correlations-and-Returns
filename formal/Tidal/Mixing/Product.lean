import Tidal.Mixing.Weighted

open Set Filter Topology Real
namespace Tidal.Mixing
noncomputable section
open BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! A test set may have curved boundaries: it suffices that its
sections in each of the two variables be intervals. -/

open Deviation

structure Connected (A : Set Pair) : Prop where
  meas : MeasurableSet A
  square : A ⊆ I ×ˢ I
  vertical : ∀ x, OrdConnected (Prod.mk x ⁻¹' A)
  horizontal : ∀ y, OrdConnected ((fun x => (x,y)) ⁻¹' A)

variable {A B : Set Pair} {w : ℝ → ℝ}

theorem average (h : Connected A) (hw : Measurable w) (hu : ∀ x, w x ∈ I) (n : ℕ) :
    (∫ x, row A x*w (gaussMap^[n] x) ∂γ) ≤
      (invariant.real A+5*decay n)*(∫ x, w x ∂γ) := by
  let f := fun p : Pair => w (gaussMap^[n] p.1)
  have hm : Measurable f := hw.comp ((measurable_gaussMap.iterate _).comp measurable_fst)
  have hi : Integrable (A.indicator f) invariant := by
    refine Integrable.indicator ((integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable ?_) h.meas
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (hu _).1]
    exact (hu _).2
  have hc (y : ℝ) : ∫ x, A.indicator f (x,y) ∂γ =
      ∫ x in (fun t => (t,y)) ⁻¹' A, w (gaussMap^[n] x) ∂γ :=
    integral_indicator (μ := γ) (f := fun x => w (gaussMap^[n] x))
      (measurable_prodMk_right h.meas)
  calc
    _ = ∫ p, A.indicator f p ∂invariant := by
      rw [integral_prod _ hi]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [row,← smul_eq_mul,← setIntegral_const,← integral_indicator (measurable_prodMk_left h.meas)]
      rfl
    _ = ∫ y, ∫ x, A.indicator f (x,y) ∂γ ∂γ := integral_prod_symm _ hi
    _ ≤ ∫ y, (column A y+5*decay n)*(∫ x, w x ∂γ) ∂γ := by
      apply integral_mono hi.integral_prod_right
        (((col_int h.meas).add (integrable_const _)).mul_const _)
      intro y
      dsimp only [Pi.add_apply]
      rw [hc y]
      exact weighted (h.horizontal y) (fun _ hy => (h.square hy).1) hw hu n
    _ = _ := by
      rw [integral_mul_const,integral_add (col_int h.meas) (integrable_const _),flip h.meas]
      simp

theorem product (h : Connected A) (hb : MeasurableSet B) (n : ℕ) :
    invariant.real (A ∩ moves n n ⁻¹' B) ≤
      (invariant.real A + 10*decay n)*invariant.real B := by
  have hB := row_meas hb
  have hi : Integrable (fun x => row B (gaussMap^[n] x)) γ :=
    Test.integrable ⟨hB.comp (measurable_gaussMap.iterate _),fun _ _ => row_mem ..⟩
  have he : (∫ x, row B (gaussMap^[n] x) ∂γ) = invariant.real B := by
    rw [← integral_map (measurable_gaussMap.iterate _).aemeasurable hB.aestronglyMeasurable,
      (measurePreserving_gaussMap.iterate n).map_eq,slice hb]
  have ha := average h hB (row_mem B) n
  rw [slice hb] at ha
  have hm := h.meas.inter ((measurable_moves n n) hb)
  have ht := hi.const_mul (5*decay n)
  have hh := hi.bdd_mul (row_meas h.meas).aestronglyMeasurable
    (c := 1) (.of_forall fun x => (Real.norm_of_nonneg (row_mem A x).1).trans_le (row_mem A x).2)
  rw [← slice hm]
  calc
    _ ≤ ∫ x, row A x*row B (gaussMap^[n] x) + 5*decay n*row B (gaussMap^[n] x) ∂γ := by
      apply integral_mono (row_int hm) (hh.add ht)
      intro x
      dsimp only [Pi.add_apply]
      rw [← add_mul]
      exact interval (h.vertical x) (fun _ hy => (h.square hy).2)
        (measurable_prodMk_left (x := gaussMap^[n] x) hb) n
    _ ≤ _ := by
      rw [integral_add hh ht,integral_const_mul,he]
      linarith only [ha]

end
end Tidal.Mixing
