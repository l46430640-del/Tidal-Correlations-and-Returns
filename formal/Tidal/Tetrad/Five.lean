import Tidal.Tetrad.Noise
import Tidal.Dial.Orientation
import Tidal.Readout.Fingerprint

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

theorem fourth (hk : 0 < K) (x y : ℝ) :
    √(√(x/((K^2)^2*y))) = √(√(x/y))/K := by
  rw [mul_comm _ y,div_mul_eq_div_div,Real.sqrt_div' _ (sq_nonneg _),
    sqrt_sq (sq_nonneg _),Real.sqrt_div' _ (sq_nonneg _),sqrt_sq hk.le]

theorem factor_time (hk : 0 < K) (M : Mat) :
    Dial.time ((K:ℂ)^2 • M) = Dial.time M/K := by
  let c := (K:ℂ)^2
  have hn := scaled_ne hk
  obtain ⟨hq,hj,hr,hf⟩ := Dial.scaled hn M
  have ht : Dial.total (c • M) = ‖c‖^2*Dial.total M := by
    obtain ⟨ha,hb,_⟩ := Dial.scale c M
    rw [Dial.total,ha,hb,← mul_add,Dial.total]
  have ha : Dial.axis (c • M) = Dial.axis M := by
    have hu : ‖c‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
    rw [Dial.axis,smul_pow,Precision.power_smul,norm_pow,Precision.power_smul,ht,
      mul_mul_mul_comm,← sq (‖c‖^2),mul_div_mul_left _ _ (pow_ne_zero _ hu),Dial.axis]
  dsimp [c] at ht ha
  simp only [Dial.time,hf,Dial.clock,Dial.rate,Dial.width,Dial.length,Dial.tilt,Dial.position,
    hq,hj,hr,ha,ht,Precision.power_smul,norm_scale hk,fourth hk]
  split <;> rw [div_mul_eq_mul_div]

theorem Related.five (h : Related K M N) :
    Dial.q N = Dial.q M ∧ Dial.time N = Dial.time M/K ∧ (Dial.fast N ↔ Dial.fast M) := by
  obtain ⟨hk,e,U,_,hu,rfl⟩ := h
  obtain ⟨ha,hb,hc⟩ := Dial.triad (e := e) hu ((K:ℂ)^2 • M)
  obtain ⟨hd,_,_,hf⟩ := Dial.scaled (scaled_ne hk) M
  exact ⟨ha.trans hd,hb.trans (factor_time hk _),hc.trans hf⟩

end
end Tidal.Tetrad
