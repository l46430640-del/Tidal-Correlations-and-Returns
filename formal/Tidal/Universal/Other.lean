import Tidal.Universal.Override

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Universal
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}
open Arrivals

variable {ε L : ℝ} {k : ℕ} {V : Plane → Prop} {S₀ : Set ℝ}

variable {Y X Z : ℕ → World} {U I : ℕ → Set ℝ} {F : ℕ → ℝ → ℝ}
  {hX : ∀ n, Solution s.P (X n)} {hY : ∀ n, Solution s.P (Y n)}
  {δ M : ℕ → ℝ}

variable {f₀ : ℝ → ℝ} {K : Set ℝ} {ρ : ℝ} {n : ℕ}

/-- After the entire approximating sequence has been fixed, give
almost every observer one prescription and a dense set of normal
observers a second, independent sequence of readings. -/
theorem Family.alternative (h : Family s hX hY Z U) :
    ∃ D : Set ℝ, D.Countable ∧ Icc 0 s.P ⊆ closure D ∧
    ∀ (I : ℕ → Set ℝ) (F : ℕ → ℝ → ℝ), (∀ j, Request (I j) (F j)) →
    ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) → ∀ M : ℕ → ℝ,
    ∀ w : ℕ → ℝ, (∀ j, w j = 0 ∨ 1 ≤ w j) →
      ∃ u : ℕ → ℕ, StrictMono u ∧
        Fits s (X := X ∘ u) (Y := Y ∘ u) (fun j => hX (u j)) (fun j => hY (u j))
          (Z ∘ u) (U ∘ u) I F δ M ∧
        ∀ x ∈ D, ∀ᶠ j in atTop, ∀ᶠ y in 𝓝 x,
          Sees (change s (hY (u j))) (Z (u j)) (U (u j)) (error δ j) (w j) y := by
  obtain ⟨a,ha⟩ := h.select
  obtain ⟨D,hd,hc,he⟩ := a.dense s.period
  refine ⟨D,hd,hc,?_⟩
  intro I F hf δ hδ M w hw
  have hz := hd.measure_zero volume
  have hε (j) : 0 < error δ j := lt_min (hδ j) (Prescription.tol_pos j)
  obtain ⟨u,hu,hh,hp⟩ := ha.countable hd he
    (I := fun j => region D (I j) (w j)) (F := fun j => value D (F j) (w j))
    (δ := fun j => error δ j/2) (fun j => replace (hf j) hz _) (fun j => half_pos (hε j)) M
  refine ⟨u,hu,fun j => ?_,fun x hx => ?_⟩
  · obtain ⟨_,_,hb⟩ := h.bounded (size s.P M j)
    exact restore hz (hε j) (min_le_left ..) (hb (u j)) (hh j)
  exact (hp x hx).mono fun j hj => see hj hx (hw j)
    ((min_le_left ..).trans (half_le_self (hε j).le))

end
end Tidal.Universal
