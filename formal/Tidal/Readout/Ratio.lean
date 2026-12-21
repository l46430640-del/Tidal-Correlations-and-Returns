import Tidal.Readout.Truncate

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

def headroom (U L : ℕ → ℝ) (i : ℕ) := min (amount U L i) (Tilt.reserve (U i))

theorem part {r u v : ℝ} (hv : 0 < v) (hu : 0 < u) (hr : 0 < r) (hh : r ≤ u) :
    r/u ≤ min r v / min u v ∧ min r v / min u v ≤ 1 := by
  refine ⟨?_,(div_le_one (lt_min hu hv)).mpr (min_le_min hh le_rfl)⟩
  by_cases e : r ≤ v
  · rw [min_eq_left e]
    exact div_le_div_of_nonneg_left hr.le (lt_min hu hv) (min_le_left ..)
  rw [min_eq_right (le_of_not_ge e),min_eq_right ((le_of_not_ge e).trans hh),div_self hv.ne']
  exact (div_le_one hu).mpr hh

theorem limit_ratio (hy : Bounded b U) (h : Room U L) :
    Tendsto (fun i => limit U L i/headroom U L i) atTop (𝓝 1) := by
  have h₀ := (adaptive h one_pos).2
  have hp : ∀ᶠ i in atTop,
      choose U L i/amount U L i ≤ limit U L i/headroom U L i ∧
        limit U L i/headroom U L i ≤ 1 := by
    filter_upwards [h.top.eventually (eventually_gt_atTop 0),
      (sufficient_precision hy h).top.eventually (eventually_gt_atTop 0),
      hy.top.eventually (eventually_gt_atTop 1)] with i hi hc hu
    have := log_pos hu
    exact part (div_pos (zero_lt_one.trans hu) (by positivity)) hi hc
      (sub_le_self _ (sqrt_nonneg _))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ tendsto_const_nhds
    (hp.mono fun _ hi => hi.1) (hp.mono fun _ hi => hi.2)

theorem full_reserve (hy : Bounded b U) (hx : Watch.Typical x) (h : Room U L)
    (hd : ∃ c > 0, ∀ᶠ i in atTop, c*b.area i ≤ amount U L i) :
    limit U L =ᶠ[atTop] (Tilt.reserve ∘ U) := by
  obtain ⟨c,hc,he⟩ := hd
  filter_upwards [he,(modest hy hx).2.2.eventually_lt_const (half_pos hc),
    (adaptive h one_pos).2.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    b.area_top.eventually (eventually_gt_atTop 0),h.top.eventually (eventually_gt_atTop 0)]
    with i hi hr hh ht ha
  exact min_eq_right (by linarith only [hi,(div_lt_iff₀ ht).mp hr,(lt_div_iff₀ ha).mp hh])

end
end Tidal.Readout
