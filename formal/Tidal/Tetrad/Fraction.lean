import Tidal.Tetrad.Widths
import Tidal.Tetrad.Instrument
import Tidal.Tolerance.Budget
import Tidal.Tolerance.Fraction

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


open BianchiIX Entropy Crossover

include f h hw

theorem share_bounds :
    ∀ᶠ i in atTop, let F := interval s r μ q b d i
      gaussMap^[i] y/3 < F ∧ F < 2*gaussMap^[i] y ∧ 1/Crossover.size i^2/3 < F := by
  obtain ⟨_,hp⟩ := f.typical.exists_pair
  filter_upwards [Tolerance.phase_bounds b,Tolerance.fraction_floor b hp.left] with i hi hu
  dsimp only
  rw [interval,share f h hw]
  exact ⟨hi.1,hi.2,hu⟩

theorem tolerance_band :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e →
    ∀ N, sufficient (reading s μ q T e) N (era r d b i) (K*log (era r d b i)) →
      Tolerance.Fits N (interval s r μ q b d i) ∧
      (¬Fast s μ q → 9/64*interval s r μ q b d i < Precision.radius N ∧
        3/64*(1/Crossover.size i^2) < Precision.radius N) := by
  obtain ⟨K,hk,he⟩ := instrument f h hw one_pos
  refine ⟨K,hk,?_⟩
  filter_upwards [he,share_bounds f h hw] with i hi hx T ht e he N hn
  have hh := hi _ ht _ he _ hn
  have hc := Tolerance.fits hh.width
  rw [ratio_left f h hw,← b.share_eq,← share f h hw] at hc
  change Tolerance.Fits N (interval s r μ q b d i) at hc
  refine ⟨hc,fun hf => ?_⟩
  have hl := hc.2.2.2 (mt hh.branch.mp hf)
  exact ⟨hl,by linarith only [hl,hx.2.2]⟩

end
end Tidal.Tetrad
