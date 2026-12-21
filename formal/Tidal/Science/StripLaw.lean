import Tidal.Science.Cubic

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

namespace Strip

abbrev band := Recurrence.band
def test (a : ℝ) (z : Pair) : ℝ := if |z.1-z.2| ≤ a then 1 else 0

theorem measured (a : ℝ) : MeasurableSet (band a) :=
  Recurrence.measured a

theorem law {a : ℝ} (ha : 0 ≤ a) : (∫ z, test a z ∂area) ≤ 2*a := by
  have h := Recurrence.upper a
  have hi : test a = (band a).indicator 1 := by
    ext z
    unfold test
    simp only [indicator,band,Recurrence.band,mem_ofPred,Pi.one_apply]
  rw [hi,integral_indicator_one (measured a),measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal (by positivity)).le

theorem off (a : ℝ) : ∀ᵐ z ∂area, |z.1-z.2| ≠ a := by
  rw [ae_iff,area,Measure.prod_apply]
  · have he (x : ℝ) : phase (Prod.mk x ⁻¹' {z : Pair | ¬ |z.1-z.2| ≠ a}) = 0 := by
      apply measure_mono_null (t := {x-a,x+a}) _ (((Set.finite_singleton _).insert _).measure_zero Tidal.phase)
      intro y hy
      have hh : |x-y| = a := not_not.mp hy
      rcases le_total y x with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh
        exact .inl (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
      exact .inr (show y = x+a by linarith)
    simp only [he,lintegral_zero]
  exact (measurableSet_eq_fun (continuous_fst.sub continuous_snd).abs.measurable measurable_const).compl.compl

theorem regular (a : ℝ) : ∀ᵐ z ∂area, ContinuousAt (test a) z := by
  filter_upwards [off a] with z hz
  have hc : ContinuousAt (fun p : Pair => |p.1-p.2|) z :=
    (continuousAt_fst.sub continuousAt_snd).abs
  rcases hz.lt_or_gt with hh|hh
  · refine (continuousAt_const (y := (1:ℝ))).congr ?_
    filter_upwards [hc.eventually (gt_mem_nhds hh)] with p hp
    exact (if_pos (le_of_lt hp)).symm
  refine (continuousAt_const (y := (0:ℝ))).congr ?_
  filter_upwards [hc.eventually (lt_mem_nhds hh)] with p hp
  exact (if_neg (not_le_of_gt hp)).symm

theorem limit {x y A C A' C' : ℝ} (p : PairData x y) (b : Logbook A C x) (c : Logbook A' C' y)
    {s t : Ranks.Alignment} (hs : Matching s t) (a : ℝ) :
    Tendsto (Ranks.mean (test a) b.rank c.rank s t) atTop (𝓝 (∫ z, test a z ∂area)) := by
  exact p.continuous.area_limit b.follows c.follows hs
    (Measurable.ite (measured a) measurable_const measurable_const)
    (C := 1) (by intro z; unfold test; split <;> norm_num) (regular a)

end Strip

end
end Tidal.Letter
