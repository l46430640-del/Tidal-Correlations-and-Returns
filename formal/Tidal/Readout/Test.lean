import Tidal.Readout.Model

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

/-- Convert a test made on the report itself without assuming in
advance that the noise lies in the regular ball. -/
theorem test (hk : 0 < K) :
    ∀ᶠ T in atTop, ∀ {W N : Mat} {Z z l m : ℝ}, Model W T Z z K →
      0 ≤ l → weight (W-N) ≤ exp l → log 3 ≤ m → Allows (loss K) m l (area N) →
      Resolves N T Z (K*log T) ∧ |Tilt.phase N-z| ≤ exp (-m) := by
  let R := K+|2*log (1-1/2)|
  have hr : 0 < R := by unfold R; positivity
  filter_upwards [eventually_ge_atTop 4,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Selection.log_dominated 1 (2*R)] with T ht hl he W N Z z l m h hc hn hm hp
  rw [pow_one] at he
  have hy := log_nonneg (show 1 ≤ max 2 (area N) from one_le_two.trans (le_max_left ..))
  have hg := Tilt.transfer h.exact hc hn (by
    unfold Allows at hp
    linarith only [hp,hm,mul_nonneg (positive hk).le hy])
  have hh : |area N-T| ≤ R*log T := hg.clock.trans (by
    unfold R
    linarith only [mul_le_mul_of_nonneg_left hl (abs_nonneg (2*log (1-1/2))),
      neg_le_abs (2*log (1-1/2))])
  have hw : log T/2 ≤ log (max 2 (area N)) :=
    (Snapshot.compare ht (hh.trans (by linarith only [he]))).1.trans
      (log_le_log (by linarith only [ht,he,(abs_le.mp hh).1]) (le_max_right ..))
  refine h.phase ht hc ((log_pos (by norm_num : (1:ℝ) < 3)).le.trans hm) hn ?_
  change m+l+2*(K+1+2*R)*log (max 2 (area N)) ≤ 2*area N at hp
  linarith only [hp,(abs_le.mp hh).2,mul_le_mul_of_nonneg_left hw
    (show 0 ≤ K+1+2*R by positivity)]

end
end Tidal.Readout
