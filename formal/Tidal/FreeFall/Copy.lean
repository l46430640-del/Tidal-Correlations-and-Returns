import Tidal.FreeFall.Proper
import Tidal.Records.Arcs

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

def localLaw (z : Reference) (α : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) :=
  let v := u ∘ z.clock
  let β := z.line α
  (v t).unit ∧
  HasDerivAt β (z.o.R t*((v t).b/(v t).G)) t ∧ ∀ i,
    HasDerivAt (fun s => (v s).atAxis i)
      (acceleration (pose z.o t (β t)).rates (v t) i/(v t).G) t

theorem scale (d : ℝ) (r : Frame.Rates) (v : Velocity) (i : Axis) :
    acceleration (Vacuum.scale d r) v i = d*acceleration r v i := by
  simp only [acceleration,contract,Vacuum.scale_connection,mul_neg,mul_add,mul_assoc]

theorem local_law (h : Parallel s α u (z.clock t))
    (hc : Copy s z t (α (z.clock t))) : localLaw z α u t := by
  refine ⟨h.1,?_,?_⟩
  · apply ((z.angle_diff _).comp t (h.2.1.comp t (Reference.clock_diff hc.1))).congr_deriv
    have hn := z.o.npos hc.1
    change exp z.κ*(AreaWave.a s.g.v (z.site t (α (z.clock t)))*_ * z.o.n t) = _
    rw [hc.speed,← hc.area,Model.R,Reference.site]
    simp only [Function.comp_apply]
    field_simp
  intro i
  apply ((h.2.2 i).comp t (Reference.clock_diff hc.1)).congr_deriv
  change acceleration (s.rates (z.site t (α (z.clock t)))) (u (z.clock t)) i /
      (u (z.clock t)).G * _ =
    acceleration (z.polar t (α (z.clock t))).rates (u (z.clock t)) i / (u (z.clock t)).G
  rw [← hc.rates,scale,mul_div_assoc,mul_comm]

theorem geodesic (hl : Generic.Later z.o w d) (h : ∀ t ≥ d, localLaw z α u t) :
    Particle.Geodesic w (Generic.shift d (z.line α)) (Generic.shift d (u ∘ z.clock)) := by
  refine ⟨hl.start,fun _ ht => (h _ (le_add_of_nonneg_left ht)).1,?_,?_⟩
  · intro t ht
    rw [hl.area ht]
    exact (h _ (le_add_of_nonneg_left ht)).2.1.comp_add_const t d
  intro t ht i
  rw [hl.pose ht]
  exact ((h _ (le_add_of_nonneg_left ht)).2.2 i).comp_add_const t d

end
end Tidal.FreeFall
