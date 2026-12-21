import Tidal.Tetrad.Shooting
import Tidal.Tetrad.Robust
import Tidal.AtRest.Terminal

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

open Letter
variable {g : Weaver.Metric} {W P : Mat} {σ D ε c : ℝ}

open Optics

variable {τ z σ₀ : ℝ}
variable (f : Excerpt r.o (angle s r μ q) (velocity s r μ q) d b)

theorem pinned (h : Radial s r) (hf : ¬Fast s μ q)
    (hp : sin (r.angle (endPlane s μ q 0)) = 0) :
    ∀ T ≥ s.A, track s μ q T = endPlane s μ q 0 ∧ kinetic s μ q T = 0 := by
  simp only [Fast,not_or,ne_eq,not_not] at hf
  obtain ⟨hm,hk,hr⟩ := hf
  have he : μ = 0 := by
    ext i
    fin_cases i
    · exact hm
    exact hk
  subst μ
  exact fun _ ht => AtRest.pinned h hr hp ht

theorem outside (h : Radial s r) (hs : Survey r.o C) (hf : ¬Fast s μ q)
    (hT : s.A ≤ T) (hx : sin (r.angle (track s μ q T)) ≠ 0) :
    Observations s r C μ q := by
  refine away h hs (fun hp => hx ?_)
  rwa [(pinned h hf hp T hT).1]

theorem exceptional (h : Radial s r) (hs : Survey r.o C)
    (hT : s.A ≤ T) (hx : sin (r.angle x) ≠ 0) :
    ∃ q, track s 0 q T = x ∧ ¬Fast s 0 q ∧ Observations s r C 0 q := by
  obtain ⟨q,he,hr⟩ := shoot h hT 0 x 0
  have hf : ¬Fast s 0 q := by simp [Fast,hr]
  exact ⟨q,he,hf,outside h hs hf hT (by rwa [he])⟩

end
end Tidal.Tetrad
