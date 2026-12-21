import Tidal.Readout.Decision
import Tidal.Readout.Space

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

def Close (b : Logbook A C x) (P : ℕ → Mat) (K : ℝ) :=
  ∀ᶠ i in atTop, |clock P i-b.area i| ≤ K*log (b.area i)

theorem Certified.close (h : Certified b τ K P) : Close b P K := h.mono fun _ hi => hi.clock

theorem Close.range (h : Close b P K) :
    ∀ᶠ i in atTop, log (b.area i)/2 ≤ unitCost (clock P i) ∧
      unitCost (clock P i) ≤ 2*log (b.area i) := by
  filter_upwards [h,b.area_top.eventually (Selection.log_dominated 1 (2*K)),
    b.area_top.eventually (eventually_ge_atTop 4)] with i hi he ht
  rw [pow_one] at he
  rw [unitCost,max_eq_right (show 2 ≤ clock P i by linarith only [ht,he,(abs_le.mp hi).1])]
  exact Snapshot.compare ht (hi.trans (by linarith only [he]))

theorem Close.room (h : Close b P K) (hk : 0 < K) :
    Room (clock P) L ↔ b.Within L := by
  constructor
  · intro hr D hd
    filter_upwards [h,h.range,hr (2*(D+2*K)) (by positivity)] with i hi he hh
    unfold amount at hh
    linarith only [hh,(abs_le.mp hi).2,mul_le_mul_of_nonneg_left he.1
      (show 0 ≤ D+2*K by positivity)]
  intro hr D hd
  filter_upwards [h,h.range,hr (2*(D+K)) (by positivity)] with i hi he hh
  unfold amount
  linarith only [hh,(abs_le.mp hi).1,mul_le_mul_of_nonneg_left he.2 hd.le]

theorem Close.equivalent (h : Close b P K) (hr : b.Within L) :
    Tendsto (fun i => amount (clock P) L i/amount b.area L i) atTop (𝓝 1) := by
  have ha := room_iff.mpr hr
  have hh := ha.ratio.const_mul (2*K)
  rw [mul_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [h,ha.top.eventually (eventually_gt_atTop 0),
    b.area_top.eventually (eventually_ge_atTop 2)] with i hi hp hl
  rw [Real.norm_eq_abs,div_sub_one hp.ne',abs_div,abs_of_pos hp,← mul_div_assoc,
    div_le_div_iff_of_pos_right hp,unitCost,max_eq_right hl]
  unfold amount
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos two_pos,mul_assoc]
  exact mul_le_mul_of_nonneg_left hi two_pos.le

end
end Tidal.Readout
