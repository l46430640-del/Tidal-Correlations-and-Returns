import Tidal.Focus.Clock

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}
variable {F G : Field} {X : ℝ → V}
variable {s : Strip} {i j : I} {M : ℝ}
variable {U W Z Y : ℝ → V} {e j₀ : ℝ}

namespace Strip

def driftRate (s : Strip) (l : Field) (x p : V) :=
  l.onPath x + fixed 2*s.a.onPath x*lateral p + s.h.onPath x*(lateral p*lateral p)
def growth (s : Strip) (x p : V) :=
  (s.h.dt.onPath x+s.h.dx.onPath x*(s.C.onPath x*lateral p))*(vertical p*vertical p) +
    fixed 2*s.h.onPath x*(vertical p*vertical p)*lateral p*s.drift x p

theorem Longest.ratio (h : s.Longest x p) {l : Field} (hl : ∀ q, s.N.dt q = l q*s.N q) :
    Rate (s.speed x p) (s.speed x p*s.driftRate l x p) := by
  apply ((s.N.along h.trip.travel).mul h.vertical_rate).eq
  intro i
  simp only [speed,drift,driftRate,ContinuousMap.mul_apply,ContinuousMap.add_apply,Field.apply,
    fixed_apply,hl,s.side]
  linear_combination (s.a (i,x i)*lateral p i*vertical p i)*s.scale (i,x i)

theorem Longest.growth_rate (h : s.Longest x p) (d : ℝ) :
    Rate (s.expansion x p d) (s.growth x p) := by
  apply (((s.h.along h.trip.travel).mul (h.vertical_rate.mul h.vertical_rate)).sub (constant d)).eq
  intro i
  simp only [Strip.growth,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.zero_apply,fixed_apply]
  ring

end Strip

end
end Tidal.Focus
