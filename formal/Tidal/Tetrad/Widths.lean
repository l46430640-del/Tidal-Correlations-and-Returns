import Tidal.Tetrad.Appointment
import Tidal.Generic.Single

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

variable (h : Radial s r) (hw : Optical.Travel r.o l)

def interval (s : Model) (r : Reference) (μ q : Plane) (b : Logbook A C y) (d : ℝ) (i : ℕ) :=
  (elapsed s μ q (era r d b i)-elapsed s μ q (announcement r d b i)) /
    remaining s μ q (announcement r d b i)

include f h hw

theorem widths :
    let F := interval s r μ q b d
    (∀ᶠ i in atTop, (b.word i = true → F i < 499/1000) ∧
      (b.word i = false → 17/100 < F i)) ∧
    (∀ η ∈ Ioo (0:ℝ) 1, Span.frequencyAtLeast (fun i => F i < η) (log (1+9*η/16)/log 2) ∧
      Span.frequencyAtLeast (fun i => 1-η < F i) (1-log (2-η^5)/log 2)) ∧
    liminf F atTop = 0 ∧ limsup F atTop = 1 := by
  have hm := f.typical.marginal b
  have he : interval s r μ q b d = b.share := funext (share f h hw)
  dsimp only
  rw [he]
  exact ⟨b.split,fun _ he => Span.widths hm he,Span.extremes hm⟩

end
end Tidal.Tetrad
