import Tidal.FreeFall.Proper
import Tidal.Island.Causal
import Tidal.Reduced.Causal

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

variable {R V : ℝ → ℝ} {J : Set ℝ}

theorem confined (hr : Horizon.Remaining R V) (hd : R a < d)
    (hf : ContinuousOn α (Ici a))
    (hv : ∀ t ≥ a, |α t-α a| ≤ d → ∃ v, HasDerivAt α v t ∧ |v| ≤ V t) :
    ∀ t ≥ a, |α t-α a| < R a := fun _ ht =>
  Horizon.confined hr ht (hf.mono Icc_subset_Ici_self)
    (fun _ hs he => hv _ hs.1 (he.trans hd.le))

theorem trapped (hr : Horizon.Remaining R V) (hd : R a < d) (h : Island.Causal s.g a α)
    (hv : ∀ t ≥ a, ∀ y ∈ J, AreaWave.a s.g.v (t,y) = V t)
    (hx : ∀ y, |y-α a| ≤ d → y ∈ J) : ∀ t ≥ a, α t ∈ J := by
  have hf : ContinuousOn α (Ici a) := by
    intro t ht
    obtain ⟨_,hh,_⟩ := h _ ht
    exact hh.continuousAt.continuousWithinAt
  have hh := confined hr hd hf (fun t ht he => by
    rw [← hv t ht _ (hx _ he)]
    exact h _ ht)
  exact fun t ht => hx _ ((hh t ht).le.trans hd.le)

end
end Tidal.FreeFall
