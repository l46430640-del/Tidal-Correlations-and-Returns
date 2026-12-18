import Tidal.Science.Logbook

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open Deviation (bit median)
open scoped Classical ENNReal

open Letter (bits)
variable {E : Set ℝ} {f : ℝ → ℝ}

theorem constant_prefix (hc : ContinuousOn f E) (hb : ∀ y ∈ E, Crossover.Base (f y))
    (y : E) (n : ℕ) :
    ∀ᶠ z : E in 𝓝 y, ∀ i ≤ n,
      bits (f y) i = bits (f z) i ∧ digit (f y) i = digit (f z) i := by
  obtain ⟨ε,hε,he,hn⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    (((hb _ y.2).prefix 1).and ((Crossover.depth_top (f y)).eventually
      (eventually_gt_atTop n)))).exists
  have hu := Metric.tendsto_nhds.mp (hc.domRestrict.continuousAt (x := y)) ε hε
  filter_upwards [hu] with z hz i hi
  have hd : |f y-f z| ≤ 1*ε := by
    rw [one_mul,abs_sub_comm,← Real.dist_eq]
    exact hz.le
  obtain ⟨ha,he'⟩ := he _ (hb _ z.2).typical.1 hd
  refine ⟨he' i (by omega),?_⟩
  rw [← (hb _ y.2).typical.1.nat_digit,← (hb _ z.2).typical.1.nat_digit,ha i (by omega)]

end
end Tidal.Echo
