import Tidal.FreeFall.Start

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

def phase (s : Model) (μ q : Plane) := rider s μ (Prescription.launch s.b μ q)
def track (s : Model) (μ q : Plane) := line (phase s μ q)
def tangentAt (s : Model) (μ q : Plane) := velocity (form s μ) (phase s μ q)
def label (s : Model) (μ q : Plane) :=
  Voyage.representative s.period (limUnder atTop (track s μ q))

theorem free (s : Model) (μ q : Plane) :
    Geodesic s (track s μ q) (tangentAt s μ q) :=
  follows s μ (Prescription.launch s.b μ q)

theorem data (s : Model) (μ q : Plane) :
    phase s μ q s.A = Prescription.launch s.b μ q :=
  Reduced.launch ..

theorem launch (s : Model) (μ q : Plane) :
    let p := (s.A,q 0)
    let v := tangentAt s μ q s.A
    track s μ q s.A = q 0 ∧ s.U p * v.x = μ 0 ∧
      s.V p * v.y+s.g.q p*μ 0 = μ 1 ∧
      s.Bx p * v.b + μ 0*s.G p + μ 1*s.H p = q 1 := by
  have he : track s μ q s.A = q 0 := congrFun (data s μ q) 0
  have hh := charges s μ (s.A,q 0) (phase s μ q s.A 1)
  have hv : tangentAt s μ q s.A = shell (form s μ) (s.A,q 0) (phase s μ q s.A 1) :=
    congrArg (fun x => shell (form s μ) (s.A,x) (phase s μ q s.A 1)) he
  dsimp only
  rw [hv]
  refine ⟨he,hh.1,hh.2.1,?_⟩
  rw [hh.2.2,data,Model.G,Model.H,Marked.data,Marked.data]
  change q 1 - (μ 0*s.b 0 (q 0)+μ 1*s.b 1 (q 0)) + _ + _ = _
  ring

theorem position (h : Homogeneous.Branch s.P s.g) (μ q : Plane) :
    ∃ y, Tendsto (track s μ q) atTop (𝓝 y) ∧ label s μ q = Voyage.representative s.period y := by
  obtain ⟨_,_,hr⟩ := h.roots
  have he : ∀ t ≥ s.A, Flight (Pilot.metric s.g (Reduced.charge s.K μ)) (phase s μ q) t :=
    fun _ ht => drive _ _ _ ht
  exact ⟨_,(h.destination hr s.positive he).1,rfl⟩

end
end Tidal.FreeFall
