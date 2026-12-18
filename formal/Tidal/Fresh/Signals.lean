import Tidal.Fresh.Minimum

open Set Filter Topology Real
namespace Tidal.Fresh
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near)

open Letter
variable {D E : Set ℝ} {l δ d C σ c : ℝ} {u : Flux.Base} {r : ℕ → ℝ}

abbrev DataLaw (E : Set ℝ) :=
  (ℕ → ℝ) → (ℕ → Bool) → (ℕ → ℕ) → (E → ℕ → Bool) → (E → ℕ → ℕ) → Prop

/-- All axes, cuts and realizations at the two stations. -/
def Signals (p : Letter.Family δ d C σ l c u D) (P : DataLaw E) :=
  ∀ x y : ℝ, ∀ v t : Particle.Velocity, ∀ (b : Logbook (u 0) C (Selection.record u l))
    (w : ∀ z : E, Logbook (u 0) C (Selection.record u z)),
    Echo.Station (p.world 0).g b x v d →
    (∀ z : E, Echo.Station (p.world (z-l)).g (w z) y t d) →
    ∀ (a : Axes b) (j : ℕ → Scan.Cut) (e : ∀ z : E, Axes (w z)) (k : E → ℕ → Scan.Cut),
      let X := a.signal (p.world 0).g
      let Y (z : E) := (e z).signal (p.world (z-l)).g
      P (fun i => (b.continuants i).1) (Scan.word X j) (Scan.lengths X j)
        (fun z => Scan.word (Y z) (k z)) (fun z => Scan.lengths (Y z) (k z))

theorem signals (p : Letter.Family δ d C σ l c u D) (P : DataLaw E)
    (hx : Point (Selection.record u l))
    (h : P (Q (Selection.record u l)) (bits (Selection.record u l)) (digit (Selection.record u l))
      (fun z => bits (Selection.record u z)) (fun z => digit (Selection.record u z))) :
    Signals p P := by
  intro x y v t b w hb hw a j e k
  have hu := hb.scan a j
  have hv := fun z => (hw z).scan (e z) (k z)
  dsimp only
  simp only [b.Q_eq hx,hu.1,hu.2,fun z => (hv z).1,fun z => (hv z).2]
  exact h

abbrev Minimum := {s : ℝ → ℕ // Tendsto s (𝓝[>] 0) atTop}

def GoodSets (E D : Set ℝ) (l : ℝ) (U : Minimum → Set ℝ) :=
  ∀ s, U s ⊆ D ∧ MeasurableSet (U s) ∧ RightFull (U s) ∧ U s ⊆ Streak.steps E l

theorem exists_windows (hδ : 0 < δ) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧ Ready (u 0) C d ∧
      ∃ E : Set ℝ, IsCompact E ∧ 0 < volume E ∧ Echo.Thick E ∧ E ⊆ Selection.selected C σ u ∧
        Echo.Uniform E (Selection.record u) ∧
        ∀ r, Resolution.Scale r → ∀ᵐ l ∂volume.restrict E, l ∈ E ∧
          (∀ᵐ m ∂volume.restrict E, PairData (Selection.record u l) (Selection.record u m)) ∧
          ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
            ∃ U, GoodSets E D l U ∧
              ∀ c, ∃ p : Letter.Family δ d C σ l c u D,
                p.Complete (fun j => Recurrence.power j) ∧ Streak.Reading p E r ∧
                ∀ s, Signals p (Windows E (U s) l s.val) := by
  obtain ⟨d,C,h⟩ := Streak.exists_streaks hδ
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,ha,hr,E,hc,hp,ht,hs,hf,hl⟩ := h A
  refine ⟨u,σ,hu,ha,hr,E,hc,hp,ht,hs,hf,fun r h₁ => ?_⟩
  filter_upwards [hl r h₁,possible hf hc.measurableSet (Selection.measurable_record u)] with l hx hj
  obtain ⟨hx,hp,D,hm,hd,hr,hw⟩ := hx
  choose U hU hU₁ hU₂ hU₃ hU₄ using (fun s : Minimum => hj D hm hr s.val s.property)
  refine ⟨hx,hp,D,hm,hd,hr,U,fun s => ⟨hU s,hU₁ s,hU₂ s,hU₃ s⟩,fun c => ?_⟩
  obtain ⟨p,hp,he⟩ := hw c
  exact ⟨p,hp,he,fun s => signals p _ (hf.regular.point _ (mem_image_of_mem _ hx)) (hU₄ s)⟩

end
end Tidal.Fresh
