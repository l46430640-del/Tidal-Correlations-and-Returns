import Tidal.FreeFall.Tangent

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

def tangent (s : Model) (α : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) :=
  direction s (t,α t) (u t)

theorem Parallel.components (h : Parallel s α u t) :
    ContinuousAt (fun t => (tangent s α u t).x) t ∧
    ContinuousAt (fun t => (tangent s α u t).y) t := by
  have hx : ContinuousAt (fun t => (u t).x) t := (h.2.2 X).continuousAt
  have hy : ContinuousAt (fun t => (u t).y) t := (h.2.2 Y).continuousAt
  have hb : ContinuousAt (fun t => (u t).b) t := (h.2.2 B).continuousAt
  have hg : ContinuousAt (fun t => (u t).G) t := (h.2.2 O).continuousAt
  have h₁ : Continuous s.U := (s.solution.first.smooth.continuous.div_const 2).rexp
  have h₂ : Continuous s.V :=
    (continuous_fst.neg.sub (s.solution.first.smooth.continuous.div_const 2)).rexp
  have h₃ : Continuous s.G := (contDiff_pi.mp s.field (.inr 0)).continuous
  have h₄ : Continuous s.H := (contDiff_pi.mp s.field (.inr 1)).continuous
  have hu := h₁.continuousAt.comp h.site
  have hv := h₂.continuousAt.comp h.site
  have hq := s.solution.second.smooth.continuous.continuousAt.comp h.site
  have ha := ((Quadrature.sm_a s.solution.driven).continuous.continuousAt.comp h.site).mul
    (hb.div hg h.1.1.ne')
  exact ⟨(h.continuous.mul ((hx.div hu (s.Upos _).ne').sub
    ((hq.mul hy).div hv (s.Vpos _).ne'))).sub ((h₃.continuousAt.comp h.site).mul ha),
    ((h.continuous.mul hy).div hv (s.Vpos _).ne').sub ((h₄.continuousAt.comp h.site).mul ha)⟩

/-- Complete a two-coordinate trajectory to the marked spacetime. -/
theorem lift (h : Geodesic s α u) :
    ∃ X Y : ℝ → ℝ, ∀ t ≥ s.A,
      HasDerivAt X (tangent s α u t).x t ∧ HasDerivAt Y (tangent s α u t).y t ∧
      HasDerivAt α (tangent s α u t).b t ∧ HasDerivAt (elapsed s α u) (rate s α u t) t ∧
      s.metric (t,α t) (tangent s α u t) (tangent s α u t) = -(rate s α u t)^2 := by
  have hx : ContinuousOn (fun t => (tangent s α u t).x) (Ici s.A) :=
    fun _ ht => (h _ ht).components.1.continuousWithinAt
  have hy : ContinuousOn (fun t => (tangent s α u t).y) (Ici s.A) :=
    fun _ ht => (h _ ht).components.2.continuousWithinAt
  exact ⟨_,_,fun t ht => ⟨primitive_deriv hx ht,primitive_deriv hy ht,(h t ht).2.1,
    h.delapsed ht,length s _ (h t ht).1⟩⟩

end
end Tidal.FreeFall
