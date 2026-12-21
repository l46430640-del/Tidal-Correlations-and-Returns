import Tidal.Universal.Extraction

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Universal
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}
open Arrivals

variable {ε L : ℝ} {k : ℕ} {V : Plane → Prop} {S₀ : Set ℝ}

variable {Y X Z : ℕ → World} {U I : ℕ → Set ℝ} {F : ℕ → ℝ → ℝ}
  {hX : ∀ n, Solution s.P (X n)} {hY : ∀ n, Solution s.P (Y n)}
  {δ M : ℕ → ℝ}

variable {f₀ : ℝ → ℝ} {K : Set ℝ} {ρ : ℝ} {n : ℕ}

variable {a : Audience s.P}

theorem Audience.reach (D : Set ℝ) (E : Set (Plane × Plane))
    (hd : D.Finite) (hd' : ∀ x ∈ D, ∃ k, x ∈ a.normal k)
    (he : E.Finite) (he' : ∀ z ∈ E, ∃ k, z.2 ∈ a.launch k z.1) :
    ∃ b, ∀ n ≥ b, D ⊆ a.normal n ∧ ∀ z ∈ E, z.2 ∈ a.launch n z.1 := by
  have h₁ : ∀ᶠ n in atTop, ∀ x ∈ D, x ∈ a.normal n := by
    refine (eventually_all_finite hd).mpr fun x hx => ?_
    obtain ⟨k,hk⟩ := hd' x hx
    exact (eventually_ge_atTop k).mono fun _ hn => a.nested hn hk
  have h₂ : ∀ᶠ n in atTop, ∀ z ∈ E, z.2 ∈ a.launch n z.1 := by
    refine (eventually_all_finite he).mpr fun z hz => ?_
    obtain ⟨k,hk⟩ := he' z hz
    exact (eventually_ge_atTop k).mono fun _ hn => a.retained z.1 hn hk
  exact eventually_atTop.mp ((h₁.and h₂).mono fun _ h => ⟨fun x => h.1 x,h.2⟩)

/-- Finite lists may grow arbitrarily fast. For fixed references, the
hypothesis on the labels holds by reflexivity. With varying references
one can always keep all the listed normals. -/
theorem Selects.roster (h : Selects s hX hY Z U a)
    (hf : ∀ j, Request (I j) (F j)) (hδ : ∀ j, 0 < δ j) (M : ℕ → ℝ)
    (D : ℕ → Set ℝ) (E : ℕ → Set (Plane × Plane))
    (hd : ∀ j, (D j).Finite) (hd' : ∀ j, ∀ x ∈ D j, ∃ k, x ∈ a.normal k)
    (he : ∀ j, (E j).Finite) (he' : ∀ j, ∀ z ∈ E j, ∃ k, z.2 ∈ a.launch k z.1)
    (hl : ∀ j, ∀ z ∈ E j, ∀ n, label (change s (hX n)) z.1 z.2 = label s z.1 z.2) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      Fits s (X := X ∘ u) (Y := Y ∘ u) (fun j => hX (u j)) (fun j => hY (u j))
        (Z ∘ u) (U ∘ u) I F δ M ∧
      ∀ j, (∀ x ∈ D j, Standing (change s (hY (u j))) (Z (u j)) (U (u j)) (I j)
        (F j) (error δ j) x) ∧
        ∀ z ∈ E j, Moving (change s (hY (u j))) (Z (u j)) (I j) (F j) (error δ j)
          (label s z.1 z.2) z.1 z.2 := by
  choose b hb using fun j => a.reach (D j) (E j) (hd j) (hd' j) (he j) (he' j)
  let J (j : ℕ) := D j ∪ (fun z : Plane × Plane => label s z.1 z.2) '' E j
  have hj (j) : (J j).Finite := (hd j).union ((he j).image _)
  obtain ⟨u,hu,hh,ha⟩ := h I F hf δ hδ M J
    (fun j => ⟨(hj j).isClosed,(hj j).continuousOn _⟩) b
  refine ⟨u,hu,hh,fun j => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := ha j
  obtain ⟨hc,hp⟩ := hb j _ h₀
  refine ⟨fun x hx => h₁ x (hc hx) (.inl hx),fun z hz => ?_⟩
  have hm := h₂ z.1 z.2 (hp z hz)
  rw [hl j z hz] at hm
  exact hm (.inr ⟨z,hz,rfl⟩)

/-- Almost every fixed observer works for *all* later profiles on
the closed pieces, with an individual starting index independent of
the profiles. The pieces and the profiles may change at each step. -/
theorem Selects.pieces (h : Selects s hX hY Z U a)
    (hf : ∀ j, Request (I j) (F j)) (hδ : ∀ j, 0 < δ j) (M : ℕ → ℝ)
    (J : ℕ → Set ℝ) (hj : ∀ j, IsClosed (J j) ∧ ContinuousOn (Prescription.tag (I j) (F j)) (J j)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      Fits s (X := X ∘ u) (Y := Y ∘ u) (fun j => hX (u j)) (fun j => hY (u j))
        (Z ∘ u) (U ∘ u) I F δ M ∧ ∀ k, ∀ j ≥ k,
      Individual (change s (hX (u j))) (change s (hY (u j))) (Z (u j)) (U (u j))
        (I j) (F j) (error δ j) (J j) (a.normal k) (a.launch k) := by
  obtain ⟨u,hu,hh,ha⟩ := h I F hf δ hδ M J hj id
  refine ⟨u,hu,hh,fun k j hk => ?_⟩
  have hk' : k ≤ u j := hk.trans (ha j).1
  exact ⟨fun x hx => (ha j).2.1 x (a.nested hk' hx),
    fun μ q hq => (ha j).2.2 μ q (a.retained μ hk' hq)⟩

end
end Tidal.Universal
