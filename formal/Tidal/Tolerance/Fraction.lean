import Tidal.Window.Duration
import Tidal.Advance.Measurement

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tolerance
noncomputable section
open scoped NNReal

open Real Turn Tides Optics Letter
open scoped Classical Matrix
variable {M N : Mat} {s m l x y z q F P d : ℝ}

open BianchiIX Entropy Watch Crossover
variable {A C : ℝ} (b : Logbook A C x)

theorem phase_bounds :
    ∀ᶠ i in atTop, gaussMap^[i] x / 3 < b.share i ∧ b.share i < 2*gaussMap^[i] x := by
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp decimal_precision.top)
  filter_upwards [b.window,b.early_error,b.late_error,
    ht.eventually_le_const (by norm_num : (0:ℝ)<1/20)] with i hi hp he ha
  have h : b.Reported i (1/20) (b.reading i) := by
    right
    refine ⟨b.E i,?_,?_⟩
    · rw [sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (zero_lt_one.trans (b.E_gt _)).le
    rw [Tube.phaseE,if_pos (b.E_gt i)]
    rfl
  have hb := div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 10)
  have hf := abs_le.mp (b.corrected (by norm_num) (by norm_num) (hp.trans hb) (he.trans hb) h)
  have hh : (2:ℝ)^b.rank i = 1+b.reading i := sub_eq_iff_eq_add'.mp (Pulse.estimate_rank b.record i)
  rw [hh] at hi
  rw [b.share_eq]
  constructor <;> linarith only [hf.1,hf.2,hi.minimum,hi.maximum,(b.chain.point.iter i).1.1]

theorem fraction_floor (hx : Watch.Typical x) :
    ∀ᶠ i in atTop, 1/size i^2/3 < b.share i := by
  filter_upwards [phase_bounds b,hx.base.safe] with i hi hs using
    (div_le_div_of_nonneg_right (hs i le_rfl).1 (by norm_num : (0:ℝ) ≤ 3)).trans_lt hi.1

end
end Tidal.Tolerance
