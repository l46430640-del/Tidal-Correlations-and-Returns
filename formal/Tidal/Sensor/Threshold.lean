import Tidal.Sensor.Boost

open Set Filter Topology Real
namespace Tidal.Letter.Sensor
open Turn (Orbit)
open Pulse Tides Spectral Optics Tidal.Frame Tidal.Precision
open scoped Matrix Matrix.Norms.Frobenius

private theorem continuity {M : Mat} (hM : invariant M ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > 0, ∀ N, weight (M-N) < d → invariant N ≠ 0 ∧ ‖special N-special M‖ < τ := by
  have ht (i : ℕ) : Continuous (fun N : Mat => Matrix.trace (N^i)) :=
    (continuous_id.pow i).matrix_trace
  have hc : ContinuousAt special M :=
    (continuousAt_const.mul ((ht 3).continuousAt.pow 2)).div
      ((ht 2).continuousAt.pow 3) (pow_ne_zero _ hM)
  have hn : ∀ᶠ N in 𝓝 M, invariant N ≠ 0 :=
    (ht 2).continuousAt.eventually (eventually_ne_nhds hM)
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp (hn.and (hc.eventually (Metric.ball_mem_nhds _ hτ)))
  refine ⟨d,hd,fun N hN => ?_⟩
  rw [Precision.frobenius,← dist_eq_norm,dist_comm] at hN
  simpa only [Metric.mem_ball,dist_eq_norm] using h hN

/-- At a fixed event the inverse square accuracy scale protects a
prescribed absolute accuracy, uniformly in all launches and triads.
No algebraic constraints are imposed on the report. -/
theorem fixed_event {o : Orbit} {t y τ : ℝ} (ht : 0 ≤ t) (ho : o.a ≤ t)
    (he : Outside (S (pose o t y))) (hτ : 0 < τ) :
    ∃ k > 0, ∀ {A₀ C x} {b : Logbook A₀ C x} {g},
      b.a.o = o → b.θ t = y → Actual g b → ∀ (f : Axes b) (N : Mat),
        let W := f.weyl g (b.age t)
        b.start.G^2*weight (W-N) < k → invariant N ≠ 0 ∧ ‖special N-special W‖ < τ := by
  have hv := pose_valid ho y
  have hh : special (A (pose o t y)) = S (pose o t y) := by
    have h := physical_index hv (lapse_pos ho y)
    rwa [physical_eq hv,units (by simp [phase_ne hv,(lapse_pos ho y).ne'])] at h
  obtain ⟨d,hd,h⟩ := continuity (M := A (pose o t y))
    (norm_pos_iff.mp (signal (hh.symm ▸ he))) hτ
  have hp := o.rpos ho
  refine ⟨d/(320*o.R t)^2,by positivity,?_⟩
  intro A₀ C x b g ha hy p f N W hN
  have hu := b.geodesic.unit t ht
  have hr := Gauge.rotation (f.ortho _ ht) hu (f.time _ ht)
  obtain ⟨V,rfl⟩ := surj (e := f.e t) hr N
  dsimp only [W] at hN ⊢
  rw [f.at_age _ ht,Axes.matrix,Gauge.rest_change _ _ (f.ortho _ ht) hu,p.measurement _ ht] at hN ⊢
  have hw : b.start.G^2*weight (b.tide t-V) < d/(320*o.R t)^2 := by
    simpa only [weight,reframe,← map_sub,← sub_mul,← mul_sub,Gauge.unmapped,Gauge.power_eq hr] using hN
  have hc : body b.a b.θ t = pose o t y := by rw [body,ha,hy]
  have hm := (reduce (b := b) ht V).2
  rw [hc,ha] at hm
  have he' := (lt_div_iff₀ (by positivity : 0 < (320*o.R t)^2)).mp hw
  obtain ⟨h₁,h₂⟩ := h (normalized b t V) (hm.trans_lt (by linarith only [he']))
  have hx : Dial.unit b.a.o b.θ t ≠ 0 := factor_ne (pose_valid (b.geodesic.zero.le.trans ht) _)
    (lapse_pos (b.geodesic.zero.le.trans ht) _)
  obtain ⟨h₃,h₄⟩ := unroll hu hx V
  have hi : special (b.tide t) = S (pose o t y) := by
    rw [← hc]
    exact Boost.index hu (pose_valid (b.geodesic.zero.le.trans ht) _) (lapse_pos (b.geodesic.zero.le.trans ht) _)
  rw [normalized,h₃,hh] at h₂
  change _ ∧ ‖special _ - special (reframe (f.e t) (Gauge.spatial (f.e t) (b.v t)) (b.tide t))‖ < τ
  rw [(rotated hr _).2.1,(rotated hr _).2.2,(rotated hr _).2.2,← map_sub,Gauge.norm,hi]
  exact ⟨(map_ne_zero_iff _ (Gauge.parity _).injective).mpr (h₄.mp h₁),h₂⟩

end Tidal.Letter.Sensor
