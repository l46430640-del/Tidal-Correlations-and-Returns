import Tidal.Advance.Accept
import Tidal.Advance.Automatic

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Particle Tides Instant Spectral Watch

variable {A C x c : ℝ} {b : Logbook A C x} {g : Weaver.Metric}
  {M Y r : ℕ → ℝ} {N : ℕ → Mat}

namespace Snapshot
open scoped Matrix.Norms.Frobenius

theorem units {W V : Mat} {s : ℂ} {t : ℝ} (hs : s ≠ 0)
    (h : Guard.Accept (s • W) V t) : ∃ N, Guard.Accept W N t ∧ phase V = phase N := by
  refine ⟨s⁻¹ • V,?_,by rw [phase,phase,Tides.units (inv_ne_zero hs)]⟩
  rw [Guard.Accept,(Tidal.Precision.scale hs W).exactRadius,Precision.frobenius,
    Precision.frobenius,norm_smul] at h
  rw [Guard.Accept,Precision.frobenius,Precision.frobenius,
    ← mul_le_mul_iff_right₀ (norm_pos_iff.mpr hs),← norm_smul,smul_sub,smul_inv_smul₀ hs]
  rw [mul_left_comm ‖s‖]
  exact h

theorem absolute (n : ℕ) {V : ℕ → Mat} (hv : Cost.Reads atTop b.a.o b.w.bit V)
    {s : ℂ} (hs : s ≠ 0) {k : ℝ}
    (hn : ∀ᶠ i in atTop, Optics.weight (s • V i-N i) ≤ exp (k*log (b.area i)^(n+1))) :
    b.Full (nats n ∘ N) ∧ ∀ᶠ i in atTop,
      ∃ D, Guard.Accept (V i) D (exp (-nats n (N i))) ∧ phase (N i) = phase D := by
  obtain ⟨K,hK,h⟩ := hv
  obtain ⟨L,hL,h₀⟩ := accepts n (show 0 < K+|log ‖s‖| by positivity) k
  have hh : ∀ᶠ i in atTop, |Cost.area (N i)-b.area i| ≤ L*log (b.area i) ∧
      Guard.Accept (s • V i) (N i) (exp (-nats n (N i))) := by
    filter_upwards [h,hn,b.era.late_time.eventually h₀,(tendsto_log_atTop.comp b.era.late_time).eventually
      (eventually_ge_atTop 1)] with i hi he hl ht
    have ha := hi.scale hs
    have hx : K*log (b.area i)+|log ‖s‖| ≤ (K+|log ‖s‖|)*log (b.area i) := by
      change 1 ≤ log (b.area i) at ht
      linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg (log ‖s‖))]
    exact hl _ _ _ ⟨ha.valid,ha.clock.trans hx,ha.field.trans hx⟩ he
  exact ⟨b.automatic n (Y := Cost.area ∘ N) hL (hh.mono fun _ hi => hi.1),
    hh.mono fun i hi => units hs hi.2⟩

end Snapshot

end
end Tidal.Letter
