import Tidal.Fan.Curves

open Set Filter Topology Real
namespace Tidal.Fan
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near Sign side)

open Letter
open Fresh (Signals Minimum Windows)
variable {δ : ℝ}

abbrev MinimumAtMark := {b : ℕ → ℕ // Tendsto b atTop atTop}

def Spectrum (E : Set ℝ) (l : ℝ) (U : Minimum → Set ℝ)
    (a : MinimumAtMark → Minimum) : Fresh.DataLaw E := fun q u r V T =>
  Choices E l u r V T ∧
  (∀ s, Windows E (U s) l s.val q u r V T) ∧
  ∀ b, AllCurves E (U (a b)) l b.val u r V T

theorem exists_spectrum (hδ : 0 < δ) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧ Ready (u 0) C d ∧
      ∃ E : Set ℝ, IsCompact E ∧ 0 < volume E ∧ Echo.Thick E ∧ E ⊆ Selection.selected C σ u ∧
        Echo.Uniform E (Selection.record u) ∧
        ∀ r, Resolution.Scale r → ∀ᵐ l ∂volume.restrict E, l ∈ E ∧
          (∀ᵐ m ∂volume.restrict E, PairData (Selection.record u l) (Selection.record u m)) ∧
          ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
            ∃ U, Fresh.GoodSets E D l U ∧ ∃ a, ∀ c,
              ∃ p : Letter.Family δ d C σ l c u D,
                p.Complete (fun j => Recurrence.power j) ∧ Streak.Reading p E r ∧
                Signals p (Spectrum E l U a) := by
  obtain ⟨d,C,h⟩ := Streak.exists_streaks hδ
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,ha,hr,E,hc,hp,ht,hs,hf,hl⟩ := h A
  refine ⟨u,σ,hu,ha,hr,E,hc,hp,ht,hs,hf,fun r h₁ => ?_⟩
  have hm := Selection.measurable_record u
  filter_upwards [hl r h₁,Fresh.possible hf hc.measurableSet hm,choices hf hc.measurableSet hm,
    Streak.sharp hf hc.measurableSet hm] with l hx hj hb ha
  obtain ⟨hx,hp,D,hD,hd,hr,hw⟩ := hx
  choose U hU hU₁ hU₂ hU₃ hU₄ using (fun s : Minimum => hj D hD hr s.val s.property)
  choose a hA using (fun b : MinimumAtMark => compatible hf hx b.property)
  refine ⟨hx,hp,D,hD,hd,hr,U,fun s => ⟨hU s,hU₁ s,hU₂ s,hU₃ s⟩,a,fun c => ?_⟩
  obtain ⟨p,hp,he⟩ := hw c
  refine ⟨p,hp,he,Fresh.signals p _ (hf.regular.point _ (mem_image_of_mem _ hx)) ?_⟩
  exact ⟨hb,hU₄,fun b =>
    all_curves (limit hf hx ha) hb (hU₃ _) (a b).property (hA b) (hU₄ _)⟩

end
end Tidal.Fan
