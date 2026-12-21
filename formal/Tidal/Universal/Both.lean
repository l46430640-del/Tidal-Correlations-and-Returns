import Tidal.Universal.Other
import Tidal.Universal.Category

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

/-- For arbitrary spatial prescriptions, observers in a dense Gδ
additionally see every finite string of outcomes arbitrarily late and
to any precision, in consecutive members of the selected sequence. -/
theorem Family.both (h : Family s hX hY Z U)
    (hf : ∀ j, Request (I j) (F j)) (hδ : ∀ j, 0 < δ j) (M : ℕ → ℝ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      Fits s (X := X ∘ u) (Y := Y ∘ u) (fun j => hX (u j)) (fun j => hY (u j))
        (Z ∘ u) (U ∘ u) I F δ M ∧
      ∀ᶠ x in residual ℝ, x ∈ Icc 0 s.P →
        Rich s (Y := Y ∘ u) (fun j => hY (u j)) (Z ∘ u) (U ∘ u) x := by
  obtain ⟨D,_,hc,ha⟩ := h.alternative
  obtain ⟨w,hw,hh⟩ := programme
  obtain ⟨u,hu,hr,hp⟩ := ha I F hf δ hδ M w hw
  exact ⟨u,hu,hr,rich (δ := δ) hc hh hp⟩

end
end Tidal.Universal
