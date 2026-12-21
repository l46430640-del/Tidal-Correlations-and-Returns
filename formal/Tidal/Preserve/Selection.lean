import Tidal.Preserve.Observers
import Tidal.Universal.Both
import Tidal.Returns.Global

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Preserve
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity
open scoped ContDiff Classical
variable {s : Model} {p : Point} {K : Set Point} {Y : ℕ → World}
  {hY : ∀ n, Solution s.P (Y n)}

open FreeFall
variable {Z X : ℕ → World} {U : ℕ → Set ℝ}
  {hX : ∀ n, Solution s.P (X n)}

open Pilot Arrivals
variable {S : Set ℝ} {f : ℝ → ℝ} {δ : ℕ → ℝ} {μ q : Plane} {x : ℝ}

variable {M : ℕ → ℝ}

variable {o : Turn.Orbit} {κ c θ C : ℝ}

def Covers (s : Model) (hX : ∀ n, Solution s.P (X n)) (hY : ∀ n, Solution s.P (Y n))
    (Z : ℕ → World) (U : ℕ → Set ℝ) :=
  Universal.Family s hX hY Z U ∧
  ∀ S f, Request S f → ∃ u : ℕ → ℕ, StrictMono u ∧
    Outcome s (X := X ∘ u) (Y := Y ∘ u) (fun n => hX (u n))
      (fun n => hY (u n)) (Z ∘ u) (U ∘ u) S f ∧
    ∀ᶠ x in residual ℝ, x ∈ Icc 0 s.P →
      Universal.Rich s (Y := Y ∘ u) (fun n => hY (u n)) (Z ∘ u) (U ∘ u) x

theorem select (h : Universal.Family s hX hY Z U)
    (hd : ∀ n, Destination (change s (hX n))) : Covers s hX hY Z U := by
  refine ⟨h,?_⟩
  intro S f hf
  obtain ⟨u,hu,he,hr⟩ := h.both (I := fun _ => S) (F := fun _ => f)
    (fun _ => hf) Prescription.tol_pos (fun _ => 0)
  exact ⟨u,hu,outcome he (fun k e hp => hu.tendsto_atTop.eventually (h.background k e hp))
    (fun n => hd (u n)),hr⟩

theorem ending (h : Returns.Initial s o κ c θ) :
    ∃ (X Y : ℕ → World) (U : ℕ → Set ℝ), ∃ (hX : ∀ n, Solution s.P (X n))
      (hY : ∀ n, Solution s.P (Y n)),
      (∀ n, Typical (change s (hX n))) ∧ Covers s hX hY X U := by
  obtain ⟨X,Y,U,hX,hY,ht,hf⟩ := Universal.ending h.radial le_rfl h.time
  exact ⟨X,Y,U,hX,hY,ht,select hf (fun n => destination (ht n))⟩

theorem original (h : Returns.Initial s o κ c θ) (hs : Generic.Survey o C) :
    ∃ (Y : ℕ → World) (U : ℕ → Set ℝ), ∃ hY : ∀ n, Solution s.P (Y n),
      Covers s (X := fun _ => s.g) (fun _ => s.solution) hY (fun _ => s.g) U := by
  have ht : Typical s := ⟨o,κ,c,θ,C,h.radial,hs,h.time⟩
  obtain ⟨Y,U,hY,hf⟩ := Universal.original ht
  exact ⟨Y,U,hY,select hf (fun _ => destination ht)⟩

theorem starting (h : Homogeneous.Branch s.P s.g) :
    ∃ (Z Y : ℕ → World) (U : ℕ → Set ℝ), ∃ hY : ∀ n, Solution s.P (Y n),
      (∀ n, Insertion.Source s.P (Z n)) ∧
      Covers s (X := fun _ => s.g) (fun _ => s.solution) hY Z U := by
  obtain ⟨Z,Y,U,hY,hz,hf⟩ := Universal.starting h
  exact ⟨Z,Y,U,hY,hz,select hf (fun _ => FreeFall.position h)⟩

end
end Tidal.Preserve
