import Tidal.Tolerance.Bounds
import Tidal.Window.Split

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tolerance
noncomputable section
open scoped NNReal

open Real Turn Tides Optics Letter
open scoped Classical Matrix
variable {M N : Mat} {s m l x y z q F P d : ℝ}

/-- Error tolerance relative to the total power of the extreme roots.
The normalization removes the dependence on the boost. -/
def normalized (M : Mat) := Precision.radius M * power M/Dial.total M

def Fits (M : Mat) (F : ℝ) :=
    9/32*F < normalized M ∧ normalized M < 5*F ∧
    Precision.radius M < 5*F ∧ (¬Dial.fast M → 9/64*F < Precision.radius M)

theorem fits {B : ℝ} (h : Span.Indicates (Dial.q M) B) : Fits M (1-1/B) := by
  obtain ⟨hl,hu,hb,hc⟩ := reading h.range
  unfold Fits normalized
  refine ⟨?_,?_,?_,fun hn => ?_⟩
  · linarith only [hl,h.maximum]
  · linarith only [hu,h.minimum]
  · linarith only [hb,h.minimum]
  linarith only [hc hn,h.maximum]

end
end Tidal.Tolerance
