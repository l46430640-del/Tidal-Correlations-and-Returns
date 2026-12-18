import Tidal.Advance.Retained

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Selection Data
open Instant Particle Tides Spectral Residue

open Watch

variable {A C x c : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {M r : ℕ → ℝ}

namespace Logbook
variable (b) {d : ℝ}

theorem large_area : ∀ᶠ i : ℕ in atTop, (i:ℝ)/2 ≤ b.area i := by
  have ht := forward b.era.late
  filter_upwards [b.era.wide,ht.eventually (Selection.log_dominated 5 (256*C))]
    with i hi hh
  unfold current at hh
  unfold area
  linarith only [b.chain.uniform_late i,(abs_le.mp hi.area).1,hh]

theorem proportion (hd : 0 < d) : Watch.Precision (fun i => d*b.area i) := by
  refine ⟨b.era.late_time.const_mul_atTop hd,?_⟩
  have hu := log_size_zero.mul_const (2/d)
  rw [zero_mul] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [b.era.late_time.eventually (eventually_gt_atTop 0)] with i hi
    exact div_nonneg (log_size_pos i).le (mul_pos hd hi).le
  filter_upwards [b.large_area,eventually_gt_atTop (0:ℕ)] with i hi hn
  have hp : 0 < (i:ℝ) := by positivity
  have ha : 0 < b.area i := lt_of_lt_of_le (by positivity) hi
  rw [show log (Crossover.size i)/i*(2/d) = log (Crossover.size i)/(d*(i/2:ℝ)) by field_simp]
  exact div_le_div_of_nonneg_left (log_size_pos i).le (by positivity)
    (mul_le_mul_of_nonneg_left hi hd.le)

theorem within (hd : d < 2) : b.Within (fun i => d*b.area i) := by
  intro K _
  filter_upwards [b.era.late_time.eventually (Selection.log_dominated 1 (K/(2-d)))]
    with i hi
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hd)] at hi
  unfold area
  linarith

end Logbook

end
end Tidal.Letter
