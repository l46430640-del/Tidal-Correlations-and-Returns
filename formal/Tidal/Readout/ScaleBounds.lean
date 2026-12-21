import Tidal.Readout.Distance

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

structure Bounded (b : Logbook A C x) (Y : ℕ → ℝ) : Prop where
  upper : ∃ K > 0, ∀ᶠ i in atTop, Duration.Range K (b.area i) (Y i)

theorem clearance_units (ha : a ≠ 0) (W : Mat) :
    clearance (a • W) = ‖a‖*clearance W := by
  rw [clearance,(Precision.scale ha W).exactRadius,Optics.weight,Precision.power_smul,
    sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _),mul_left_comm]
  rfl

theorem bounded_in (p : Actual g b) (ha : a ≠ 0) (hr : Measured g b a τ L P)
    (h : Room (clock P) L) : Bounded b (clock P) := by
  obtain ⟨K,hK,hc⟩ := p.clearance_bound
  have hp := norm_pos_iff.mpr ha
  let J := Cutoff.coefficient C
  have hj : 0 < J := Cutoff.coefficient_pos C
  refine ⟨J+1+1,by positivity,?_⟩
  filter_upwards [hc,hr,h.top.eventually (eventually_ge_atTop (log 2)),
    b.area_top.eventually (Selection.log_dominated 1 (K+|log ‖a‖|)),
    b.area_top.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp b.area_top).eventually (eventually_ge_atTop 1),
    b.area_top.eventually (eventually_ge_atTop (log ‖a‖))] with i hi hh h₀ hk ht hd hz
  obtain ⟨hu,hl,f,hf⟩ := hh
  change 1 ≤ log (b.area i) at hd
  rw [pow_one] at hk
  refine span ht hd ?_ ?_ (comparison hl h₀ hf)
  · rw [clearance_units ha]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi f _ hu).le hp.le)
    conv_rhs => lhs; rw [← exp_log hp]
    rw [← exp_add,exp_le_exp]
    linarith only [hk,neg_le_abs (log ‖a‖),le_mul_of_one_le_right (abs_nonneg (log ‖a‖)) hd]
  rw [clearance_units ha]
  refine le_trans (mul_le_mul_of_nonneg_left (p.clearance_ceiling f hu) hp.le) ?_
  rw [mul_left_comm,← exp_log hp,← exp_nat_mul,← exp_add,← exp_nat_mul,
    mul_le_mul_iff_right₀ two_pos,exp_le_exp]
  push_cast
  unfold J
  linarith only [hz,le_mul_of_one_le_right (two_pos.le.trans ht) (one_le_pow₀ hd (n := 3)),ht]

theorem bounded (p : Actual g b) (hr : Measured g b 1 τ L P) (h : Room (clock P) L) :
    Bounded b (clock P) := bounded_in p one_ne_zero hr h

variable (hy : Bounded b U)
include hy

theorem Bounded.top : Tendsto U atTop atTop := by
  obtain ⟨_,_,he⟩ := hy.upper
  exact Tilt.level_top he

theorem Bounded.units : ∀ᶠ i in atTop, log (b.area i) ≤ 2*unitCost (U i) := by
  obtain ⟨_,_,he⟩ := hy.upper
  filter_upwards [he,hy.top.eventually (eventually_ge_atTop 4),
    b.area_top.eventually (eventually_gt_atTop 0)] with i hi hu ht
  rw [unitCost,max_eq_right (by linarith : 2 ≤ U i),← Nat.cast_ofNat (n := 2),← log_pow]
  exact log_le_log ht (by nlinarith only [hi.1,hu])

theorem Bounded.covers (h : Room U L) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ i in atTop, K*log (b.area i)+log 2 ≤ amount U L i := by
  filter_upwards [hy.units,h (2*K+1) (by positivity)] with i hi hu
  have hh : log 2 ≤ unitCost (U i) := log_le_log two_pos (le_max_left ..)
  linarith only [mul_le_mul_of_nonneg_left hi hk.le,hh,hu]

end
end Tidal.Readout
