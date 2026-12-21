import Tidal.Readout.Space
import Tidal.Readout.Decision

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

theorem reported_test :
    Room U L ↔ Tendsto (fun i => amount U L i/unitCost (U i)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  constructor
  · intro hr D
    filter_upwards [hr (|D|+1) (by positivity)] with i hi
    exact ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le)).trans
      ((le_div_iff₀ (unit_pos _)).mpr hi)
  intro hr D _
  filter_upwards [hr D] with i hi using (le_div_iff₀ (unit_pos _)).mp hi

theorem true_test :
    b.Within L ↔ Tendsto (fun i => amount b.area L i/log (b.area i)) atTop atTop := by
  rw [← room_iff,reported_test]
  apply tendsto_congr'
  filter_upwards [b.area_top.eventually (eventually_ge_atTop 2)] with i hi
  rw [unitCost,max_eq_right hi]

theorem reported :
    Room (clock P) L → ∀ᶠ i in atTop, 0 ≤ L i →
      0 < clearance (P i) ∧ amount (clock P) L i = log (clearance (P i)/exp (L i)) := by
  intro hr
  filter_upwards [hr.top.eventually (eventually_gt_atTop 0)] with i hi hl
  change 0 < 2*(log (clearance (P i))/2)-L i at hi
  have hn : clearance (P i) ≠ 0 := by
    intro he
    rw [he,log_zero] at hi
    linarith
  refine ⟨(clearance_nonneg _).lt_of_ne hn.symm,?_⟩
  rw [log_div hn (exp_pos _).ne',log_exp,amount,clock,Function.comp_apply,Cost.area]
  ring

end
end Tidal.Readout
