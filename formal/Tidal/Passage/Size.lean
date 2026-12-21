import Tidal.Passage.Peaks

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

def invariant (o : Orbit) (t θ : ℝ) := |(Rigidity.scalar o (t,θ)).im|
def normalized (o : Orbit) (t θ : ℝ) := reserve o θ t^4 * invariant o t θ

namespace Peak
variable (h : Peak a i t θ)
include h

theorem scaled :
    normalized a.o t θ = 3*fraction a.o t/(4*localRatio a.o t^3) := by
  have hh := a.o.hpos h.active
  have hz := h.unit
  have he := h.wave
  rw [normalized,Surge.reserve,Passage.invariant,fraction,amp,localRatio]
  field_simp
  rw [sq_sqrt he.le]
  linarith only [congrArg (fun y => y*a.o.e t) h.orientation]

end Peak

end
end Tidal.Passage
