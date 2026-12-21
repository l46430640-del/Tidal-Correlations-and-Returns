import Tidal.Readout.Allowance

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

theorem shorter (hm : Watch.Precision M) (hu : Watch.Precision U) :
    Watch.Precision (fun i => min (M i) (U i)) := by
  refine ⟨tendsto_atTop.2 fun a => ?_,?_⟩
  · filter_upwards [hm.top.eventually (eventually_ge_atTop a),
      hu.top.eventually (eventually_ge_atTop a)] with i hi hh using le_min hi hh
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(Metric.tendsto_nhds.mp hm.growth) ε he,
    (Metric.tendsto_nhds.mp hu.growth) ε he] with i hi hh
  rcases le_total (M i) (U i) with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

theorem sufficient_precision (hy : Bounded b U) (h : Room U L) : Watch.Precision (choose U L) := by
  let R i := 2*b.area i - amount U L i
  have hw : b.Within R := by
    intro K hk
    filter_upwards [hy.covers h K hk] with i hi
    unfold R
    linarith only [hi,log_pos one_lt_two]
  have e : amount b.area R = amount U L := by
    ext i
    rw [amount,show R i = 2*b.area i-amount U L i from rfl,sub_sub_cancel]
  apply capacity hw
  rw [e]
  exact (adaptive h one_pos).2

theorem modest (hy : Bounded b U) (hx : Watch.Typical x) :
    Watch.Precision (Tilt.reserve ∘ U) ∧
    Tendsto (fun i => log (Tilt.reserve (U i))/i) atTop (𝓝 h) ∧
    Tendsto (fun i => Tilt.reserve (U i)/b.area i) atTop (𝓝 0) := by
  obtain ⟨K,hk,he⟩ := hy.upper
  have hh := Tilt.growth hy.top (Tilt.level_rate hx.moving (Set.mem_singleton _) hk he)
  refine ⟨Tilt.precision hh ?_,hh,Tilt.small hk he⟩
  filter_upwards [hy.top.eventually (eventually_gt_atTop 1)] with i hi
  have := log_pos hi
  exact div_pos (zero_lt_one.trans hi) (by positivity)

def limit (U L : ℕ → ℝ) (i : ℕ) := min (choose U L i) (Tilt.reserve (U i))

theorem truncate (hy : Bounded b U) (hx : Watch.Typical x) (h : Room U L) :
    Watch.Precision (limit U L) ∧ b.Within (limit U L) ∧ Fits U L (limit U L) := by
  obtain ⟨hm,_,he⟩ := modest hy hx
  refine ⟨shorter (sufficient_precision hy h) hm,?_,?_⟩
  · intro K hk
    filter_upwards [he.eventually_lt_const one_pos,b.within one_lt_two K hk,
      b.area_top.eventually (eventually_gt_atTop 0)] with i hi hh ht
    refine le_trans (add_le_add_left (min_le_right ..) _) ?_
    linarith only [hh,(div_lt_iff₀ ht).mp hi]
  intro K hk
  filter_upwards [(adaptive h hk).1] with i hi
  exact le_trans (add_le_add_left (add_le_add_left (min_le_left ..) _) _) hi

end
end Tidal.Readout
