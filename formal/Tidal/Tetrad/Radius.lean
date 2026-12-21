import Tidal.Tetrad.Fraction
import Tidal.Tetrad.ScaleTime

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

theorem slow_radius (hf : ¬Fast s μ q) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e →
    ∀ N, sufficient (reading s μ q T e) N (era r d b i) (K*log (era r d b i)) →
      3/1024 * Entropy.h^2 < Precision.radius N * log (era r d b i)^2 ∧
      9/64 * interval s r μ q b d i < Precision.radius N ∧
      Precision.radius N < 5 * interval s r μ q b d i := by
  obtain ⟨K,hk,he⟩ := tolerance_band f h hw
  refine ⟨K,hk,?_⟩
  filter_upwards [he,log_era f] with i hi hv T hT e hE N hn
  obtain ⟨h₁,h₂⟩ := hi _ hT _ hE _ hn
  have hp := mul_pos (div_pos hpos (by norm_num : (0:ℝ)<4)) (Crossover.size_pos i)
  refine ⟨?_,(h₂ hf).1,h₁.2.2.1⟩
  have hs := Crossover.size_pos i
  have hm := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hv hp.le (by decide : 2 ≠ 0))
    (show 0 < 3/64*(1/Crossover.size i^2) by positivity)
  apply lt_of_eq_of_lt _ (hm.trans_le (mul_le_mul_of_nonneg_right (h₂ hf).2.le (sq_nonneg _)))
  field_simp
  ring

end
end Tidal.Tetrad
