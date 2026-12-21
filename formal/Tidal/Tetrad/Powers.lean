import Tidal.Tetrad.Logarithm
import Tidal.Tetrad.Price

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

variable {dates fees precision : ℕ → ℝ} {data : ℕ → Readout.Reading} {reports adjusted : ℕ → Mat}

variable (hr : Quoted s r μ q d b dates fees reports)
  (hd : ∀ i, (data i).From (reports i))
open Readout (Room Bounded amount_of scale_of stamps signal)

open BianchiIX Entropy Watch Crossover
variable {n : ℕ} {k : ℝ} {Y : ℕ → ℝ}
include f

theorem fee_powers (hy : Bounded b Y)
    (he : ∀ᶠ i in atTop, fees i ≤ k*log (era r d b i)^(n+1)) (hK : 0 < K) :
    ∀ᶠ i in atTop, Readout.Allows K (Snapshot.budget n (Y i)) (fees i) (Y i) := by
  have hp := tendsto_log_atTop.comp hy.top
  filter_upwards [he,hy.units,b.area_top.eventually (shift_log r.κ),
    hy.top.eventually (eventually_ge_atTop 2),hp.eventually (eventually_ge_atTop 1),
    hp.eventually (eventually_ge_atTop (K+|k| *4^(n+1)))] with i hi hu ht hy' hl hh
  change 1 ≤ log (Y i) at hl
  change K+|k| *4^(n+1) ≤ log (Y i) at hh
  rw [Readout.unitCost,max_eq_right hy'] at hu
  rw [era_eq f] at hi
  have h₀ := log_nonneg (one_lt_two.le.trans ht.2.1)
  have h₁ := pow_le_pow_left₀ h₀ (show log (b.area i+r.κ) ≤ 4*log (Y i) by
    linarith only [hu,ht.2.2.1]) (n+1)
  rw [mul_pow] at h₁
  have h₂ := pow_le_pow_right₀ hl (show 1 ≤ n+1 by omega)
  rw [pow_one] at h₂
  rw [Readout.Allows,Snapshot.budget,max_eq_right hy',pow_succ _ (n+1)]
  linarith only [hi,mul_le_mul (le_abs_self k) h₁ (pow_nonneg h₀ _) (abs_nonneg _),
    mul_le_mul_of_nonneg_right hh (zero_le_one.trans (one_le_pow₀ hl (n := n+1))),
    mul_le_mul_of_nonneg_left h₂ hK.le]

end
end Tidal.Tetrad
