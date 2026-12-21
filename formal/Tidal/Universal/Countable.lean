import Tidal.Universal.Roster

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

theorem Audience.dense (a : Audience P) (hp : 0 < P) :
    ∃ D : Set ℝ, D.Countable ∧ Icc 0 P ⊆ closure D ∧ ∀ x ∈ D, ∃ k, x ∈ a.normal k := by
  obtain ⟨E,hE,hc,hd⟩ := (Measure.dense_of_ae a.normals).exists_countable_dense_subset
  refine ⟨Ioo 0 P ∩ E,hc.mono inter_subset_right,?_,fun x hx => hE hx.2 (Ioo_subset_Ico_self hx.1)⟩
  rw [← closure_Ioo hp.ne]
  exact closure_minimal (fun x hx => isOpen_Ioo.inter_closure ⟨hx,hd x⟩) isClosed_closure

theorem Selects.countable {a : Audience s.P} (h : Selects s hX hY Z U a)
    {D : Set ℝ} (hd : D.Countable) (he : ∀ x ∈ D, ∃ k, x ∈ a.normal k)
    (hf : ∀ j, Request (I j) (F j)) (hδ : ∀ j, 0 < δ j) (M : ℕ → ℝ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      Fits s (X := X ∘ u) (Y := Y ∘ u) (fun j => hX (u j)) (fun j => hY (u j))
        (Z ∘ u) (U ∘ u) I F δ M ∧
      ∀ x ∈ D, ∀ᶠ j in atTop, Standing (change s (hY (u j))) (Z (u j)) (U (u j))
        (I j) (F j) (error δ j) x := by
  obtain ⟨d,hh⟩ := Set.countable_iff_exists_subset_range.mp hd
  have hj (j : ℕ) : (d '' Iic j).Finite := (finite_Iic j).image _
  obtain ⟨u,hu,ha,hp⟩ := h.pieces hf hδ M (fun j => d '' Iic j)
    (fun j => ⟨(hj j).isClosed,(hj j).continuousOn _⟩)
  refine ⟨u,hu,ha,fun x hx => ?_⟩
  obtain ⟨k,hk⟩ := he x hx
  obtain ⟨i,hi⟩ := hh hx
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop i] with j h₁ h₂
  exact (hp k j h₁).1 x hk ⟨i,h₂,hi⟩

end
end Tidal.Universal
