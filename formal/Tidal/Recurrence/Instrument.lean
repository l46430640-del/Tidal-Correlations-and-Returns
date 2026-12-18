import Tidal.Recurrence.Detector
import Tidal.Pencil.Triangle

open Set Filter Topology Real
namespace Tidal.Recurrence
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped Classical ENNReal

/-! The negative-axis calibration is Lipschitz on the interior strip.
Only visits there are needed for the divergence half of the test. -/

def value (x : ℝ) := Pencil.hit ((1+x)^2)
def defect (p : Pair) (i : ℕ) := |value (moves i i p).1-value (moves i i p).2|

theorem interior :
    ∃ M ≥ (0:ℝ), ∀ p ∈ zone (1/8), |value p.1-value p.2| ≤ M*|p.1-p.2| := by
  have hd : ContDiffOn ℝ 1 value (Icc (1/8:ℝ) (5/8)) := by
    unfold value Pencil.hit
    apply ContDiffOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have : 0 < (1+x)^2-1 := by nlinarith [hx.1]
    positivity
  obtain ⟨M,hM⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  refine ⟨M,M.coe_nonneg,?_⟩
  rintro p ⟨⟨ha,hb⟩,hc⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp (show |p.1-p.2| ≤ 1/8 from hc)
  simpa only [Real.dist_eq] using hM.dist_le_mul p.1 (by constructor <;> linarith)
    p.2 (by constructor <;> linarith)

theorem instrument {p : Pair} {f : ℕ → ℝ} (hp : Typical p)
    (hs : ∀ᶠ i in atTop, 8*gap p i ≤ defect p i ∧
      defect p i ≤ 4*|f i|+1/(10:ℝ)^(i+1) ∧ |f i| ≤ defect p i+1/(10:ℝ)^(i+1)) :
    Detector p f := by
  obtain ⟨M,hm,hM⟩ := interior
  refine ⟨?_,M+1,by positivity,?_⟩
  · filter_upwards [hp.separate,hs] with i hi he
    linarith only [hi,he.1,he.2.1,abs_nonneg (f i)]
  filter_upwards [hp.separate,hs] with i hi he hz
  have hb : defect p i ≤ M*gap p i := hM _ hz
  linarith only [hi,he.2.2,hb]

end
end Tidal.Recurrence
