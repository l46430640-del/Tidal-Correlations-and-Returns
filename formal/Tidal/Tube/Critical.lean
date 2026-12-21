import Tidal.Tube.Scale
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! The critical tolerance 1/a produces a logarithmic count in one
record pair. Here, as in the experiment, the first era number is 1. -/

open Letter Recurrence

theorem critical_zero : Tendsto (power 1) atTop (𝓝 0) := by
  unfold power
  simpa only [Real.rpow_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem critical_growth : ¬Summable (power 1) := by simp [power_sum]

theorem harmonic_ratio :
    Tendsto (fun n : ℕ => budget (power 1) n/log n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh := (tendsto_harmonic_sub_log.div_atTop ht).add_const 1
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  have he : (harmonic n:ℝ) = budget (power 1) n := by
    simp [harmonic,budget,power,one_div]
  simp only [he]
  field_simp
  ring

theorem Reliable.logarithmic {A C A' C' x y : ℝ}
    (r : Reliable (power 1) (x,y)) (b : Logbook A C x) (c : Logbook A' C' y) :
    Tendsto (fun n => (count b c (power 1) n:ℝ)/log n) atTop (𝓝 coefficient) := by
  have hh := (r.shrinking (power_mem zero_le_one) b c critical_zero critical_growth).mul
    harmonic_ratio
  rw [mul_one] at hh
  refine hh.congr' ?_
  have ht := budget_grows (fun i => (power_mem zero_le_one i).1) critical_growth
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_div_cancel₀ hn.ne'

end
end Tidal.Tube
