import Tidal.Tetrad.Sweep
import Tidal.Precision.Arbitrary
import Tidal.Cost.Robust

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

theorem norm_scale (hk : 0 < K) : ‖(K:ℂ)^2‖ = K^2 := by
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]

theorem scaled_ne (hk : 0 < K) : (K:ℂ)^2 ≠ 0 :=
  pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hk.ne')

namespace Related
variable (h : Related K M N)
include h

theorem power_eq : power N = K^4 * power M := by
  obtain ⟨hk,e,U,_,hu,rfl⟩ := h
  rw [rotate,Gauge.unmapped,Gauge.power_eq hu,Precision.power_smul,norm_scale hk,← pow_mul]

theorem distance : weight N = K^2 * weight M := by
  rw [Optics.weight,h.power_eq,show K^4 = (K^2)^2 by ring,sqrt_mul (sq_nonneg _),sqrt_sq (sq_nonneg _)]
  rfl

theorem clearance : Cost.clearance N = K^2 * Cost.clearance M := by
  rw [Cost.clearance,h.precision.exactRadius,h.distance,mul_left_comm,Cost.clearance]

theorem regular : Precision.invariant N ≠ 0 ↔ Precision.invariant M ≠ 0 := by
  obtain ⟨hk,e,U,_,hu,rfl⟩ := h
  rw [show rotate e U _ = Precision.reframe e U ((K:ℂ)^2 • M) from rfl,
    (Precision.rotated hu _).2.1,map_ne_zero_iff _ (parity e).injective,Precision.invariant_smul,
    mul_ne_zero_iff]
  exact and_iff_right (pow_ne_zero _ (scaled_ne hk))

/-- Every complex perturbation can be pulled back. The speciality
index error is unchanged even under reversal of frame orientation. -/
theorem noise (P : Mat) :
    ∃ W, Related K W P ∧ weight (N-P) = K^2 * weight (M-W) ∧
      ‖special P-special N‖ = ‖special W-special M‖ := by
  obtain ⟨hk,e,U,he,hu,rfl⟩ := h
  obtain ⟨Q,hq⟩ := Precision.surj (e := e) hu P
  let W := ((K:ℂ)^2)⁻¹ • Q
  have hp : P = rotate e U ((K:ℂ)^2 • W) := by
    rw [show (K:ℂ)^2 • W = Q from smul_inv_smul₀ (scaled_ne hk) _]
    exact hq
  rw [hp]
  refine ⟨W,⟨hk,e,U,he,hu,rfl⟩,?_,?_⟩
  · exact distance (show Related K (M-W) _ from
      ⟨hk,e,U,he,hu,by rw [smul_sub,rotate,rotate,rotate,mul_sub,sub_mul,map_sub]⟩)
  rw [index e hu,index e hu,Tides.units (scaled_ne hk),Tides.units (scaled_ne hk),← map_sub,Gauge.norm]

end Related

end
end Tidal.Tetrad
