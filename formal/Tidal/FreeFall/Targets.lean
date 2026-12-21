import Tidal.FreeFall.Launch
import Tidal.FreeFall.Terminal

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

def speed (s : Model) (μ q : Plane) := Prescription.finalSpeed s.g (track s μ q)
def final (s : Model) (μ q : Plane) :=
  limUnder atTop fun t => s.index (t,track s μ q t)

def Stops (s : Model) (μ q : Plane) :=
  Settles s (track s μ q) (speed s μ q)

def Oscillates (s : Model) (μ q : Plane) :=
  Records.Flight s (track s μ q) (left s (track s μ q) (tangentAt s μ q))

structure Reaches (b : ℕ → Model) (μ q : Plane) (x : ℝ) : Prop where
  target : 1 ≤ x
  settles : ∀ᶠ i in atTop, Stops (b i) μ q
  speeds : Tendsto (fun i => speed (b i) μ q) atTop (𝓝 x)
  readings : Tendsto (fun i => final (b i) μ q) atTop (𝓝 (Ranks.Kasner x:ℂ))

def record (s : Model) {Y : ℕ → World} (H : ∀ n, Solution s.P (Y n)) (μ q : Plane) :=
  fun n => track (change s (H n)) μ q

theorem index_eq (s : Model) (μ q : Plane) :
    final s μ q = Prescription.finalIndex s.g (track s μ q) := by
  unfold final
  simp_rw [s.index_eq]
  rfl

theorem reaches (h : Prescription.Realized Y (record s H μ q) x) :
    Reaches (fun i => change s (H i)) μ q x := by
  refine ⟨h.target,h.stops.mono (fun _ he => settles he),h.speeds,?_⟩
  simp_rw [index_eq]
  exact h.indices

theorem free_at (h : ∀ n, Insertion.Source s.P (X n))
    (hf : Insertion.Free s.P X Y (record s H μ q) x) :
    (x = 0 ∧ ∀ᶠ n in atTop, Oscillates (change s (H n)) μ q) ∨
    (Reaches (fun i => change s (H i)) μ q x ∧ ∀ᶠ i in atTop,
      Stops (change s (H i)) μ q ∧ |speed (change s (H i)) μ q-x| < Prescription.tol i) := by
  rcases hf with ⟨hx,hg⟩|⟨hh,hg⟩
  · exact Or.inl ⟨hx,hg.mono fun i ht => stays (free (change s (H i)) μ q) (h i) ht⟩
  exact Or.inr ⟨reaches hh,hg.mono fun _ hi => ⟨settles hi.1,hi.2⟩⟩

end
end Tidal.FreeFall
