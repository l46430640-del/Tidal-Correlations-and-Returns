import Tidal.Science.Process
import Tidal.Deviation.Variation

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Complete blocks of actual lengths and bits, paired after deletion.
The matching and the bounded test can both depend on the two records. -/

variable {A C x y : ℝ}
variable (b : Logbook A C x) (c : Logbook A C y)

def comparisons (N : ℕ) (s t : Finset ℕ) (k : ℕ) (F : Marks k → ℝ) :=
  let m := s.card-(k-1)
  (∑ i ∈ Finset.range m, F (segment b c (fun _ => s) (fun _ => t) N i k))/m

def Adaptive (k : ℕ) (δ η : ℝ) (N : ℕ) (μ : Measure Pair) (common : Prop) :=
  ∀ s ∈ keep η N, ∀ t ∈ keep η N, s.card = t.card → (common → s = t) →
    0 < s.card-(k-1) ∧ ∀ F : Marks k → ℝ, (∀ w, |F w| ≤ 1) →
      |comparisons b c N s t k F - ∫ q, F (readout (Deviation.record k) q) ∂μ| ≤ δ

theorem adaptive (d : Logbook A C x) (h : Protected (x,y)) (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ η > 0, ∀ᶠ N : ℕ in atTop,
      Adaptive b d k δ η N Ranks.diagonal True ∧ Adaptive b c k δ η N invariant False := by
  obtain ⟨η,hη,hg⟩ := h k δ hd
  refine ⟨η,hη,?_⟩
  filter_upwards [hg] with N hn
  have after : Adaptive b c k δ η N invariant False := by
    intro s hs t ht he _
    let u : Trial := ⟨N,(x,y),s,t,(kept.mp hs).1,(kept.mp ht).1,he⟩
    obtain ⟨hu,_,hv⟩ := hn u rfl rfl (kept.mp hs).2
    refine ⟨hu,fun F hf => ?_⟩
    unfold comparisons
    simp only [segment_eq]
    exact hv F hf
  refine ⟨?_,after⟩
  intro s hs t ht he same
  obtain rfl := same trivial
  obtain ⟨hp,hf⟩ := after s hs s hs rfl (fun _ => rfl)
  refine ⟨hp,?_⟩
  intro F hF
  let copy (w : Marks k) := fun i => ((w i).1,(w i).1)
  have hm : Measurable (fun q => F (readout (Deviation.record k) q)) :=
    (measurable_of_countable F).comp (record_label k).meas
  rw [Ranks.diagonal,integral_map Ranks.mirror_meas.aemeasurable hm.aestronglyMeasurable]
  have hg := hf (fun w => F (copy w)) (fun w => hF _)
  convert! hg using 1
  simp only [comparisons,segment,copy,b.digits,d.digits,b.word_eq,d.word_eq]
  rfl

end
end Tidal.Letter
