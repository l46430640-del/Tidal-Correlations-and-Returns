import Tidal.Readout.Equivalence
import Tidal.Readout.Selector

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

theorem dates (b : Logbook A C x) :
    ∀ᶠ i in atTop, log (Crossover.size i) ≤ 2*unitCost (b.area i) := by
  filter_upwards [b.large_area,b.area_top.eventually (eventually_ge_atTop 4)] with i hi ht
  rw [unitCost,max_eq_right (by linarith : 2 ≤ b.area i),← Nat.cast_ofNat (n := 2),
    ← log_pow]
  refine log_le_log (Crossover.size_pos i) ?_
  unfold Crossover.size
  nlinarith only [hi,ht]

theorem capacity (h : b.Within L)
    (hm : Tendsto (fun i => M i/amount b.area L i) atTop (𝓝 1)) :
    Watch.Precision M := by
  have hr := room_iff.mpr h
  have hh : ∀ᶠ i in atTop, amount b.area L i/2 ≤ M i := by
    filter_upwards [hr.top.eventually (eventually_gt_atTop 0),
      hm.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with i hi he
    linarith only [(lt_div_iff₀ hi).mp he]
  refine ⟨tendsto_atTop_mono' _ hh (hr.top.atTop_div_const two_pos),?_⟩
  have hu := hr.ratio.const_mul 4
  rw [mul_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hr.top.eventually (eventually_gt_atTop 0),hh] with i hi he
    exact div_nonneg (log_size_pos i).le ((half_pos hi).le.trans he)
  filter_upwards [hr.top.eventually (eventually_gt_atTop 0),hh,dates b] with i hi he ht
  apply (div_le_div_of_nonneg_left (log_size_pos i).le (half_pos hi) he).trans
  apply (div_le_div_of_nonneg_right ht (half_pos hi).le).trans
  exact le_of_eq (by ring)

theorem factor {V : ℕ → ℝ} {d : ℝ} (h : Tendsto U atTop atTop)
    (hf : Tendsto (fun i => V i/U i) atTop (𝓝 d))
    (hg : Tendsto (fun i => U i/M i) atTop (𝓝 1)) :
    Tendsto (fun i => V i/M i) atTop (𝓝 d) := by
  have ht := hf.mul hg
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi using div_mul_div_cancel₀ hi.ne'

end
end Tidal.Readout
