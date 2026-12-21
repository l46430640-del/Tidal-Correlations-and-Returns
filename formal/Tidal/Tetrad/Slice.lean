import Tidal.Tetrad.Margin
import Tidal.Transport.Inverse

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tetrad
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Tidal.Frame Tides
open Particle (Velocity)
open Boost (Four)
open Gauge (Ortho Rotation parity spatial)
open scoped Classical Matrix
variable {s : Model} {r : Reference} {K t x T : ℝ} {M N U : Mat} {v : Velocity} {e : Axis → Four}

open Pilot (Plane)
open FreeFall (track tangentAt)
open Transport Scattering
variable {μ q ξ : Plane} {l d C L : ℝ}

open Shadow Pulse Generic
variable {a : Train} {A y : ℝ} {b : Letter.Logbook A C y}

variable {i : ℕ} {β δ η θ u : ℝ} {γ : ℝ → ℝ} {w : ℝ → Velocity}

/-- A finite-time slice carries all canonical initial data. -/
theorem complete (h : Radial s r) (hT : s.A ≤ T) (μ p : Plane) :
    ∃ q, evolve s μ T q = p := by
  let z := Transport.inverse s T ((μ,p),0)
  have he : ((z.1.1,evolve s z.1.1 T z.1.2) : Plane × Plane) = (μ,p) :=
    congrArg Prod.fst (h.inverse_right hT ((μ,p),0))
  obtain ⟨hm,hp⟩ := Prod.mk.inj he
  exact ⟨z.1.2,hm ▸ hp⟩

theorem slice (h : Radial s r) (hT : s.A ≤ T) (x : ℝ) (hv : v.unit) :
    ∃ μ q, FreeFall.track s μ q T = x ∧ tangentAt s μ q T = v := by
  let μ : Plane := ![s.U (T,x)*v.x,s.V (T,x)*v.y+s.g.q (T,x)*(s.U (T,x)*v.x)]
  let p : Plane := ![x,s.Bx (T,x)*v.b+Marked.pairing μ (current s T x)]
  obtain ⟨q,hq⟩ := complete h hT μ p
  have hx : FreeFall.track s μ q T = x := congrFun hq 0
  have hp : kinetic s μ q T + Marked.pairing μ (current s T (FreeFall.track s μ q T)) =
      s.Bx (T,x)*v.b+Marked.pairing μ (current s T x) := congrFun hq 1
  rw [hx] at hp
  have he := add_right_cancel hp
  let u := tangentAt s μ q T
  have hc : s.U (T,x)*u.x = μ 0 ∧ s.V (T,x)*u.y+s.g.q (T,x)*μ 0 = μ 1 ∧
      s.Bx (T,x)*u.b = kinetic s μ q T := by
    rw [← hx]
    exact FreeFall.charges s μ _ _
  refine ⟨μ,q,hx,Particle.velocity_ext (FreeFall.free s μ q T hT).1 hv ?_ ?_ ?_⟩
  · exact mul_left_cancel₀ (s.Upos (T,x)).ne' hc.1
  · exact mul_left_cancel₀ (s.Vpos (T,x)).ne' (add_right_cancel hc.2.1)
  · exact mul_left_cancel₀ (s.Bpos (T,x)).ne' (hc.2.2.trans he)

end
end Tidal.Tetrad
