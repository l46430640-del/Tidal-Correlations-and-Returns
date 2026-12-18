import Tidal.Percentile.Key
import Tidal.Percentile.Mass

open Set Filter Topology Real
namespace Tidal.Percentile
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory Letter
open scoped Classical ENNReal

variable {k : ℕ} {w r : ℝ}

def below (s t : ℝ) (a : Marks k) := (pair a).1 ≤ s ∧ (pair a).2 ≤ t

def test (s t : ℝ) (a : Marks k) : ℝ := if below s t a then 1 else 0

theorem test_bound (s t : ℝ) (a : Marks k) : |test s t a| ≤ 1 := by
  unfold test; split <;> norm_num

def event (k : ℕ) (s t : ℝ) :=
  {p | below s t (readout (Deviation.record k) p)}

theorem probability (μ : Measure Pair) (k : ℕ) (s t : ℝ) :
    (∫ p, test s t (readout (Deviation.record k) p) ∂μ) = μ.real (event k s t) := by
  have hm : MeasurableSet (event k s t) :=
    (show MeasurableSet {a : Marks k | below s t a} from
      (Set.to_countable _).measurableSet).preimage (record_label k).meas
  rw [← integral_indicator_one hm]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : below s t (readout (Deviation.record k) p) <;> simp [test,Set.indicator,event,hp]

theorem Fine.bound (h : Fine k r) (hw : w ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (s t : ℝ) :
    |mass w (event k s t)-law w s t| ≤ 2*r := by
  have hi : mass w (lower (s-r) (t-r)) ≤ mass w (event k s t) := by
    refine mass_mono hw ?_
    rintro p hp ⟨hs,ht⟩
    change Ranks.rank p.1 ≤ s-r at hs
    change Ranks.rank p.2 ≤ t-r at ht
    obtain ⟨ha,hb⟩ := h.pair_close hp
    exact ⟨by linarith [(abs_le.mp ha).2],by linarith [(abs_le.mp hb).2]⟩
  have hj : mass w (event k s t) ≤ mass w (lower (s+r) (t+r)) := by
    refine mass_mono hw ?_
    rintro p hp ⟨hs,ht⟩
    obtain ⟨ha,hb⟩ := h.pair_close hp
    change Ranks.rank p.1 ≤ s+r ∧ Ranks.rank p.2 ≤ t+r
    exact ⟨by linarith [(abs_le.mp ha).1],by linarith [(abs_le.mp hb).1]⟩
  rw [rectangle] at hi hj
  apply abs_le.mpr
  constructor
  · linarith only [hi,law_step hw hr (le_of_eq (sub_add_cancel s r).symm)
      (le_of_eq (sub_add_cancel t r).symm)]
  linarith only [hj,law_step hw hr (le_refl (s+r)) (le_refl (t+r))]

end
end Tidal.Percentile
