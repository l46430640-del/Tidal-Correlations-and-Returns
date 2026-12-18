import Tidal.Areal.Pieces

open Set Filter Topology Real
namespace Tidal.Areal
noncomputable section
open Turn State Flux MeasureTheory
open scoped Classical ENNReal

/-! The unrestricted sum counts a fiber once for each crossing,
even for a section with infinitely many returns. -/

def number (f : Screen → Screen) (S : Set Screen) (v : Screen) : ℝ≥0∞ :=
  ∑' u, if u ∈ S ∧ f u = v then (1:ℝ≥0∞) else 0

variable {f : Screen → Screen} {S : Set Screen} {U : ℕ → Set Screen}

theorem single (hi : InjOn f S) : number f S = (f '' S).indicator 1 := by
  funext v
  by_cases hv : v ∈ f '' S
  · rw [indicator_of_mem hv,Pi.one_apply]
    obtain ⟨u,hu,rfl⟩ := hv
    rw [number,tsum_eq_single u,if_pos ⟨hu,rfl⟩]
    exact fun u' hn => if_neg fun h => hn (hi h.1 hu h.2)
  rw [indicator_of_notMem hv,number]
  simp [show ∀ u, ¬(u ∈ S ∧ f u = v) from fun u h => hv ⟨u,h⟩]

theorem split_sum (h : Split f S U) (v : Screen) :
    number f S v = ∑' i, (f '' U i).indicator (1 : Screen → ℝ≥0∞) v := by
  simp_rw [← single (h.2.2 _).2,number]
  rw [ENNReal.tsum_comm (f := fun i u => if u ∈ U i ∧ f u = v then 1 else 0)]
  refine tsum_congr fun u => ?_
  rw [← h.1,mem_iUnion]
  by_cases he : ∃ i, u ∈ U i
  · obtain ⟨i,hi⟩ := he
    rw [tsum_eq_single i]
    · simp only [hi,true_and,show ∃ j, u ∈ U j from ⟨i,hi⟩]
    intro j hn
    exact if_neg fun hh => disjoint_left.mp (h.2.1 hn) hh.1 hi
  simp [show ∀ j, u ∉ U j from not_exists.mp he]

theorem sum_images (h : Split f S U) (hc : ContinuousOn f S) :
    Measurable (number f S) ∧
    (∫⁻ v, number f S v) = ∑' i, volume (f '' U i) := by
  have hm (i) := (h.2.2 i).1.image_of_continuousOn_injOn
    (hc.mono (show U i ⊆ S from h.1 ▸ subset_iUnion U i)) (h.2.2 i).2
  have hf (i) : Measurable ((f '' U i).indicator (1 : Screen → ℝ≥0∞)) :=
    measurable_one.indicator (hm i)
  rw [show number f S = _ from funext (split_sum h)]
  refine ⟨Measurable.tsum hf,?_⟩
  rw [lintegral_tsum (fun i => (hf i).aemeasurable)]
  exact tsum_congr fun i => lintegral_indicator_one (hm i)

theorem change (hS : MeasurableSet S) {g : Screen → ℝ}
    (h : ∀ u ∈ S, ∃ D : Block, HasStrictFDerivAt f D u ∧ D.det = g u)
    (hn : ∀ u ∈ S, g u ≠ 0) :
    Measurable (number f S) ∧ (∫⁻ v, number f S v) = ∫⁻ u in S, ENNReal.ofReal |g u| := by
  obtain ⟨U,hU⟩ := pieces (f := f) hS (fun u hu => by
    obtain ⟨D,hd,he⟩ := h u hu
    exact ⟨D,hd,he.symm ▸ hn _ hu⟩)
  have hd (u) (hu : u ∈ S) :
      HasFDerivAt f (fderiv ℝ f u) u ∧ (fderiv ℝ f u).det = g u := by
    obtain ⟨D,hd,he⟩ := h u hu
    rw [hd.hasFDerivAt.fderiv]
    exact ⟨hd.hasFDerivAt,he⟩
  obtain ⟨hm,he⟩ := sum_images hU (fun u hu => (hd u hu).1.continuousAt.continuousWithinAt)
  refine ⟨hm,?_⟩
  rw [he,← hU.1,lintegral_iUnion (fun i => (hU.2.2 i).1) hU.2.1]
  refine tsum_congr fun i => ?_
  have hs : U i ⊆ S := hU.1 ▸ subset_iUnion U i
  obtain ⟨h₁,h₂⟩ := hU.2.2 i
  have ht := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume h₁
    (f' := fderiv ℝ f) (fun u hu => (hd u (hs hu)).1.hasFDerivWithinAt) h₂ (fun _ => 1)
  simp only [setLIntegral_one,mul_one] at ht
  exact ht.trans (setLIntegral_congr_fun h₁ (fun u hu => by rw [(hd u (hs hu)).2]))

end
end Tidal.Areal
