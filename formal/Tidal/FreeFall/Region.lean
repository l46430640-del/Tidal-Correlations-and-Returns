import Tidal.FreeFall.Targets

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

def Chosen (b : ℕ → Model) (U : ℕ → Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (∀ᶠ i in atTop, x ∈ U i) ∧ Tendsto (fun n => Island.parameter (b n).g x) atTop (𝓝 (f x))

def Normals (s : Model) (b : ℕ → Model) (U : ℕ → Set ℝ) (S : Set ℝ) (f : ℝ → ℝ) :=
  ∀ᵐ x ∂volume, x ∈ Ico 0 s.P →
    (x ∈ S → ∀ᶠ i in atTop, Records.Returns (b i) x) ∧ (x ∉ S → Chosen b U f x)

def Journeys (s : Model) (b : ℕ → Model) (S : Set ℝ) (f : ℝ → ℝ) :=
  ∀ μ, ∀ᵐ q ∂volume, q ∈ Pilot.cell s.P 0 →
    let x := label s μ q
    (x ∈ S → ∀ᶠ i in atTop, Oscillates (b i) μ q) ∧
    (x ∉ S → Reaches b μ q (f x) ∧ ∀ᶠ i in atTop,
      Stops (b i) μ q ∧ |speed (b i) μ q-f x| < Prescription.tol i)

theorem normals (H : ∀ i, Solution s.P (Y i)) (h : ∀ i, Insertion.Source s.P (X i))
    (hf : ∀ x, 1 ≤ f x)
    (hh : Prescription.Correct s.P X Y U (Prescription.tag S f)) :
    Normals s (fun i => change s (H i)) U S f := by
  filter_upwards [hh,volume.ae_ne (0 : ℝ)] with x ht hx hc
  have he := ht hc
  constructor
  · intro hS
    have h₀ : Prescription.tag S f x = 0 := by simp [Prescription.tag,hS]
    have hv := (he.resolve_right (fun hq => by linarith only [h₀,hq.1])).2
    filter_upwards [hv] with i hi
    obtain ⟨z,C,hz⟩ := typical (h i)
    exact Records.normal hz.survey (hz.off x ⟨hc.1.lt_of_ne hx.symm,hc.2⟩)
      (hz.represents.tail (s := change s (H i)) (a := fun _ => x) hi)
  intro hS
  have h₀ : Prescription.tag S f x = f x := by simp [Prescription.tag,hS]
  rw [h₀] at he
  exact (he.resolve_left (fun hq => by linarith only [hf x,hq.1])).2

theorem journeys (h : ∀ i, Insertion.Source s.P (X i)) (hf : ∀ x, 1 ≤ f x)
    (hh : ∀ μ, ∀ᵐ q ∂volume, q ∈ Pilot.cell s.P 0 →
      Insertion.Free s.P X Y (record s H μ q) (Prescription.tag S f (label s μ q))) :
    Journeys s (fun i => change s (H i)) S f := by
  intro μ
  filter_upwards [hh μ] with q ht hc
  have he := free_at h (ht hc)
  let x := label s μ q
  constructor
  · intro hx
    have h₀ : Prescription.tag S f x = 0 := by simp [Prescription.tag,x,hx]
    exact (he.resolve_right (fun hq => by linarith only [h₀,hq.1.target])).2
  intro hx
  have h₀ : Prescription.tag S f (label s μ q) = f x := by
    change Prescription.tag S f x = f x
    simp [Prescription.tag,x,hx]
  rw [h₀] at he
  exact he.resolve_left (fun hq => by linarith only [hf x,hq.1])

end
end Tidal.FreeFall
