import Tidal.Tetrad.Allowance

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

include f

theorem era_entropy : Tendsto (fun i => log (era r d b i)/i) atTop (𝓝 Entropy.h) := by
  obtain ⟨_,hp⟩ := f.typical.exists_pair
  apply Tilt.level_rate (b := b) hp.left.moving (Set.mem_singleton _) two_pos
  filter_upwards [b.area_top.eventually (eventually_ge_atTop (2*|r.κ|)),
    (tendsto_log_atTop.comp b.area_top).eventually (eventually_ge_atTop 1)] with i hi hh
  rw [era_eq f,Duration.Range]
  have hp := (by positivity : 0 ≤ 2*|r.κ|).trans hi
  refine ⟨by linarith only [hi,neg_le_abs r.κ,hp],?_⟩
  exact le_trans (by linarith only [hi,le_abs_self r.κ,hp] : b.area i+r.κ ≤ 2*b.area i)
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh))

theorem log_era :
    ∀ᶠ i in atTop, Entropy.h/4*Crossover.size i < log (era r d b i) := by
  filter_upwards [(era_entropy f).eventually_const_lt (half_lt_self hpos),
    eventually_gt_atTop (2:ℕ)] with i hi ht
  have hh : (2:ℝ) < i := by exact_mod_cast ht
  unfold Crossover.size
  linarith only [(lt_div_iff₀ (two_pos.trans hh)).mp hi,mul_lt_mul_of_pos_left hh hpos]

end
end Tidal.Tetrad
