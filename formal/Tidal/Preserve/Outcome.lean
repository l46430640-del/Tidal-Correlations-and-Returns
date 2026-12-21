import Tidal.Preserve.Limits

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

def OnNormals (s : Model) (hY : ∀ n, Solution s.P (Y n))
    (Z : ℕ → World) (U : ℕ → Set ℝ) (S : Set ℝ) (f : ℝ → ℝ) :=
  ∀ᵐ x ∂volume, x ∈ Ico 0 s.P →
    (x ∈ S → ∀ᶠ n in atTop, Mosaic.Tail (Z n) (Y n) (fun _ => x) ∧
      Records.Returns (change s (hY n)) x) ∧
    (x ∉ S → (∀ᶠ n in atTop, x ∈ U n) ∧
      Tendsto (fun n => Island.parameter (Y n) x) atTop (𝓝 (f x)) ∧
      Tendsto (fun n => limUnder atTop (fun t => (change s (hY n)).index (t,x)))
        atTop (𝓝 (Ranks.Kasner (f x):ℂ)))

def OnFlights (s : Model) (hX : ∀ n, Solution s.P (X n)) (hY : ∀ n, Solution s.P (Y n))
    (Z : ℕ → World) (S : Set ℝ) (f : ℝ → ℝ) :=
  ∀ μ, ∀ᵐ q ∂volume, q ∈ Pilot.cell s.P 0 →
    let x n := label (change s (hX n)) μ q
    let b n := change s (hY n)
    ((∀ᶠ n in atTop, x n ∈ S) →
      ∀ᶠ n in atTop, (∃ k : ℤ, Mosaic.Tail (Z n) (Y n)
        (fun t => track (b n) μ q t + k • s.P)) ∧ Oscillates (b n) μ q) ∧
    ((∀ᶠ n in atTop, x n ∉ S) →
      (∀ᶠ n in atTop, Stops (b n) μ q ∧
        |FreeFall.speed (b n) μ q - f (x n)| < Prescription.tol n) ∧
      ∀ y, Tendsto (f ∘ x) atTop (𝓝 y) → Reaches b μ q y)

structure Outcome (s : Model) (hX : ∀ n, Solution s.P (X n)) (hY : ∀ n, Solution s.P (Y n))
    (Z : ℕ → World) (U : ℕ → Set ℝ) (S : Set ℝ) (f : ℝ → ℝ) : Prop where
  reference : Proximity s hX
  position : ∀ n, Destination (change s (hX n))
  approximation : Prescription.Approximation s.P s.A s.g Y U
  proximity : Proximity s hY
  uniform : ∀ n, Terminal (change s (hY n)) (U n)
  full : S = ∅ →
    Tendsto (fun n => Marked.fraction s.P s.A s.K s.b s.g (U n)) atTop (𝓝 1) ∧
    Tendsto (fun n => Marked.fraction s.P s.A s.K s.b (Y n) (U n)) atTop (𝓝 1)
  normals : OnNormals s hY Z U S f
  flights : OnFlights s hX hY Z S f

end
end Tidal.Preserve
