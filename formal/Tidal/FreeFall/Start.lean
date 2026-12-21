import Tidal.FreeFall.Interior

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

open Insertion

theorem shrink {D : ℕ → ℝ} (hp : ∀ i, 0 < D i) (ht : Tendsto D atTop (𝓝 0)) (s : Model) :
    Tendsto (fun i => inset s.P (D i)) atTop (𝓝 0) := by
  apply squeeze_zero (fun i => le_min (by linarith [hp i]) (by linarith [hp i,s.period]))
    (fun i => min_le_left ..)
  simpa using ht.const_mul 2

/-- In each spacetime a common late launch time works for all positions,
directions and momenta over the closed arc. -/
theorem start (s : Model) (h : Homogeneous.Branch s.P s.g) :
    ∃ (Y : ℕ → World) (d : ℕ → ℝ) (H : ∀ i, Solution s.P (Y i)),
    Marked.Converges atTop s.A s.K s.b Y s.g ∧ Prescription.Asymptotic s.A Y s.g ∧
    (∀ i, Interior s (change s (H i)) (d i)) ∧
    let U := fun i => large s.P (inset s.P (d i))
    (∀ x ∈ Ioo 0 s.P, ∀ᶠ i in atTop, x ∈ U i) ∧
    Tendsto (fun i => Marked.fraction s.P s.A s.K s.b s.g (U i)) atTop (𝓝 1) ∧
    Tendsto (fun i => Marked.fraction s.P s.A s.K s.b (Y i) (U i)) atTop (𝓝 1) := by
  obtain ⟨X,Y,d,hd,hl,hy,hf⟩ := Insertion.start h s.period s.positive s.A
  have hc := (hf s.b s.initial).1
  have h₀ := shrink (fun i => (hd i).margin) hl s
  let U := fun i => large s.P (inset s.P (d i))
  have hm (i) : MeasurableSet (U i) := measurableSet_Icc
  have he : ∀ᵐ x ∂volume, x ∈ Ico 0 s.P → ∀ᶠ i in atTop, x ∈ U i := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx hi
    exact covered h₀ ⟨hi.1.lt_of_ne (Ne.symm hx),hi.2⟩
  have hg := Marked.geometry s.period s.positive s.solution s.initial
    (fun _ => s.solution) (Prescription.reflexive s.g s.A)
  exact ⟨Y,d,fun i => (hd i).solution,hc,hy,fun i => interior (hd i),
    fun _ hx => covered h₀ hx,hg.fraction s.period s.positive hm he,
    hc.fraction s.period s.positive hm he⟩

end
end Tidal.FreeFall
