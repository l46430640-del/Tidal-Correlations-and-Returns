import Tidal.FreeFall.Region

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

open Axis
variable {α : ℝ → ℝ} {v : Velocity}

open Replica
variable {z : Reference} {C τ : ℝ} {w : Turn.Orbit}

variable {J K : Set ℝ} {G W : World}

variable {X Y : ℕ → World} {U : ℕ → Set ℝ} {S : Set ℝ} {f l : ℝ → ℝ}
  {H : ∀ n, Solution s.P (Y n)}

/-- The same marked vacuum sequence realizes both prescriptions. The
free fall choice uses the limiting position in the homogeneous model. -/
theorem prescribe (h : Homogeneous.Branch s.P s.g)
    (hs : NullMeasurableSet S volume) (hf : AEMeasurable f volume) (hq : ∀ x, 1 ≤ f x) :
    ∃ (Y : ℕ → World) (U : ℕ → Set ℝ) (H : Prescription.Approximation s.P s.A s.g Y U),
    let b := fun i => change s (H.solutions i)
    Marked.Converges atTop s.A s.K s.b Y s.g ∧
    (∀ i, Terminal (b i) (U i)) ∧ Normals s b U S f ∧ Journeys s b S f := by
  obtain ⟨X,Y,U,H,h₀,h₁,h₂⟩ := Insertion.prescribe h s.period s.positive hs hf hq s.A
  obtain ⟨hg,hv⟩ := h₂ s.b s.initial
  exact ⟨Y,U,H,hg,fun i => terminal (H.physics i),normals H.solutions h₀ hq h₁,
    journeys h₀ hq hv⟩

end
end Tidal.FreeFall
