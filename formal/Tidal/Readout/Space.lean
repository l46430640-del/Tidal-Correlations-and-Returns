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

def amount (U L : ℕ → ℝ) (i : ℕ) := 2*U i-L i
def unitCost (Y : ℝ) := log (max 2 Y)
def Room (U L : ℕ → ℝ) :=
  ∀ D > 0, ∀ᶠ i in atTop, D*unitCost (U i) ≤ amount U L i

theorem unit_pos (y : ℝ) : 0 < unitCost y :=
  log_pos (one_lt_two.trans_le (le_max_left ..))

theorem room_iff : Room b.area L ↔ b.Within L := by
  unfold Room Logbook.Within
  apply forall_congr'
  intro D
  apply forall_congr'
  intro _
  apply eventually_congr
  filter_upwards [b.area_top.eventually (eventually_ge_atTop 2)] with i hi
  rw [amount,unitCost,max_eq_right hi]
  constructor <;> intro h <;> linarith only [h]

theorem Room.top (h : Room U L) : Tendsto (amount U L) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro d
  have hl := log_pos one_lt_two
  filter_upwards [h ((|d|+1)/log 2) (by positivity)] with i hi
  apply le_trans _ hi
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  exact (mul_le_mul_of_nonneg_right ((le_abs_self d).trans (le_add_of_nonneg_right one_pos.le))
    hl.le).trans (mul_le_mul_of_nonneg_left (log_le_log two_pos (le_max_left ..)) (by positivity))

theorem Room.ratio (h : Room U L) :
    Tendsto (fun i => unitCost (U i)/amount U L i) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h (2/ε) (by positivity),h.top.eventually (eventually_gt_atTop 0)] with i hi ht
  rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos (unit_pos _) ht),div_lt_iff₀ ht]
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at hi
  linarith only [hi,unit_pos (U i)]

end
end Tidal.Readout
