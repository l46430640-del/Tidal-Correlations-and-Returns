import Tidal.Tetrad.Five
import Tidal.Dial.Time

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

theorem log_bounds {T Y : ℝ} (ht : 2 ≤ T) (hy : 2 ≤ Y) (hd : T ≤ 2*Y) : log T ≤ 2*log Y := by
  have hh := log_le_log (two_pos.trans_le ht)
    (hd.trans (show 2*Y ≤ Y^2 by nlinarith only [hy]))
  simpa only [log_pow,Nat.cast_ofNat] using hh

theorem shift_log (κ : ℝ) :
    ∀ᶠ T in atTop, 2 ≤ T ∧ 2 ≤ T+κ ∧
      log (T+κ) ≤ 2*log T ∧ log T ≤ 2*log (T+κ) := by
  filter_upwards [eventually_ge_atTop (2+2*|κ|)] with T ht
  have hb : T+κ ≤ 2*T ∧ T ≤ 2*(T+κ) ∧ 2 ≤ T ∧ 2 ≤ T+κ := by
    constructor
    · linarith [le_abs_self κ,abs_nonneg κ]
    refine ⟨?_,?_,?_⟩ <;> linarith [neg_le_abs κ,abs_nonneg κ]
  exact ⟨hb.2.2.1,hb.2.2.2,log_bounds hb.2.2.2 hb.2.2.1 hb.1,
    log_bounds hb.2.2.1 hb.2.2.2 hb.2.1⟩

theorem tolerance (hk : 0 < K) (κ : ℝ) (hc : 0 < c) :
    ∀ᶠ T in atTop, ∀ M W N P, Related K M N →
      Optics.weight (N-P) = K^2 * Optics.weight (M-W) →
      sufficient N P (T+κ) (2*(c+1)*log (T+κ)) → sufficient M W T (c*log T) := by
  have hp := sq_pos_of_pos hk
  filter_upwards [shift_log κ,tendsto_log_atTop.eventually (eventually_ge_atTop (2*κ-log (K^2)))]
    with T ht hl M W N P hn he hx
  have hu := mul_le_mul_of_nonneg_left ht.2.2.2 (add_pos hc one_pos).le
  have hv := log_nonneg (one_lt_two.le.trans ht.1)
  change 2*κ-log (K^2) ≤ log T at hl
  rcases hx with hx|hx
  · left
    rw [he] at hx
    apply le_of_mul_le_mul_left (le_trans hx _) hp
    conv_rhs => lhs; rw [← exp_log hp]
    rw [← exp_add,exp_le_exp]
    linarith only [hu,hl]
  right
  rw [he,hn.clearance,mul_left_comm _ (K^2),mul_le_mul_iff_right₀ hp] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [hu,hv]))
    (Cost.clearance_nonneg _))

theorem Related.phase (h : Related K M N) : Tilt.phase N = Tilt.phase M := by
  obtain ⟨hk,e,U,_,hu,rfl⟩ := h
  rw [Tilt.phase,index e hu,Tides.units (scaled_ne hk),Tilt.parity,Tilt.phase]

end
end Tidal.Tetrad
