import Tidal.Mixing.Interval

open Set Filter Topology Real
namespace Tidal.Mixing
noncomputable section
open BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! One-sided mixing for an interval followed by any measurable
test. The error is proportional to the probability of the test. -/

variable {t : ℝ} {s A : Set ℝ} {f : ℝ → ℝ}

theorem majorant (hs : OrdConnected s) (hi : s ⊆ I) (ht : 0 < t) :
    ∃ f, Test f ∧ Slope t⁻¹ f ∧ (∀ x ∈ s, f x = 1) ∧
      ∫ x, f x ∂γ ≤ γ.real s + 4*t := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · refine ⟨fun _ => 0,⟨measurable_const,fun _ _ => ⟨le_rfl,zero_le_one⟩⟩,
      fun _ _ _ _ => ?_,by simp,?_⟩
    · simp only [sub_self,abs_zero]; positivity
    simp; positivity
  let a := sInf s
  let b := sSup s
  have ha : BddBelow s := ⟨0,fun _ hx => (hi hx).1⟩
  have hb : BddAbove s := ⟨1,fun _ hx => (hi hx).2⟩
  have he : s ⊆ Icc a b := fun _ hx => ⟨csInf_le ha hx,le_csSup hb hx⟩
  have ho : Ioo a b ⊆ s := by
    intro z hz
    obtain ⟨x,hx,hxz⟩ := exists_lt_of_csInf_lt hn hz.1
    obtain ⟨y,hy,hzy⟩ := exists_lt_of_lt_csSup hn hz.2
    exact hs.out hx hy ⟨hxz.le,hzy.le⟩
  have hc : Icc (a-t) (b+t) ⊆ s ∪ (Icc (a-t) a ∪ Icc b (b+t)) := by
    intro x hx
    by_cases h : a < x ∧ x < b
    · exact .inl (ho h)
    push Not at h
    rcases le_or_gt x a with h'|h'
    · exact .inr (.inl ⟨hx.1,h'⟩)
    exact .inr (.inr ⟨h h',hx.2⟩)
  refine ⟨tent a b t,tent_test ..,tent_lip a b ht,fun _ hx => inside ht (he hx),?_⟩
  have h₁ := length_bound (show a-t ≤ a by linarith)
  have h₂ := length_bound (show b ≤ b+t by linarith)
  have hu := (measureReal_mono (μ := γ) hc).trans (measureReal_union_le _ _)
  have hw : γ.real (Icc (a-t) (b+t)) ≤ γ.real s + 4*t := by
    linarith only [h₁,h₂,hu,measureReal_union_le (μ := γ) (Icc (a-t) a) (Icc b (b+t))]
  apply le_trans _ hw
  rw [← integral_indicator_one measurableSet_Icc]
  refine integral_mono_ae (tent_test ..).integrable (integrable_const _ |>.indicator
    measurableSet_Icc) ?_
  filter_upwards [ae_gaussMeasure_mem_unit] with x hx
  by_cases h : x ∈ Icc (a-t) (b+t)
  · rw [indicator_of_mem h]
    exact ((tent_test a b t).unit (Ioo_subset_Icc_self hx)).2
  rw [indicator_of_notMem h,outside ht h]

theorem interval (hs : OrdConnected s) (hi : s ⊆ I) (hA : MeasurableSet A) (n : ℕ) :
    γ.real (s ∩ gaussMap^[n] ⁻¹' A) ≤ (γ.real s+5*decay n)*γ.real A := by
  obtain ⟨f,hf,hl,hg,hb⟩ := majorant hs hi (decay_pos n)
  have he := (measurable_gaussMap.iterate n) hA
  rw [← measureReal_restrict_apply' he,← integral_indicator_one hs.measurableSet]
  calc
    _ ≤ ∫ x in gaussMap^[n] ⁻¹' A, f x ∂γ := by
      apply setIntegral_mono_ae ((integrable_const _).indicator hs.measurableSet).integrableOn
        hf.integrable.integrableOn
      filter_upwards [ae_gaussMeasure_mem_unit] with x hx
      by_cases hu : x ∈ s
      · rw [indicator_of_mem hu,hg _ hu]; exact le_rfl
      rw [indicator_of_notMem hu]
      exact (hf.unit (Ioo_subset_Icc_self hx)).1
    _ = ∫ x in A, P^[n] f x ∂γ := adjoint hf hA n
    _ ≤ ∫ _ in A, (γ.real s+5*decay n) ∂γ := by
      apply setIntegral_mono_ae (hf.iterated n).integrable.integrableOn (integrable_const _).integrableOn
      filter_upwards [ae_gaussMeasure_mem_unit] with x hx
      exact (cap hf (inv_nonneg.mpr (decay_pos n).le) hl
        (Ioo_subset_Icc_self hx) n).trans (by linarith only [decay_cost n,hb])
    _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_comm]

end
end Tidal.Mixing
