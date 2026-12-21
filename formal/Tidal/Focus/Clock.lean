import Tidal.Focus.Index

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

def speed (s : Strip) (x p : V) := s.N.onPath x*vertical p
def left (s : Strip) (x p : V) := fixed (s.length x (vertical p))-integral (s.speed x p)
def drift (s : Strip) (x p : V) :=
  s.h.onPath x*lateral p+s.a.onPath x
def expansion (s : Strip) (x p : V) (d : ℝ) :=
  s.h.onPath x*(vertical p*vertical p)-fixed d

theorem speed_pos (s : Strip) (x p : V) (i : I) : 0 < s.speed x p i :=
  mul_pos (s.pos _) (positive _ _)

theorem left_rate (s : Strip) (x p : V) : Rate (s.left x p) (-s.speed x p) := by
  simpa only [zero_sub] using! (constant (s.length x (vertical p))).sub (primitive (s.speed x p))

@[simp] theorem left_start (s : Strip) (x p : V) :
    s.left x p 0 = s.length x (vertical p) := by simp [left,starts]
@[simp] theorem left_finish (s : Strip) (x p : V) : s.left x p 1 = 0 := by
  simp [left,length,total,speed]

theorem duration (s : Strip) (x p : V) : 0 < s.length x (vertical p) :=
  total_positive (x := s.speed x p) (fun i => (s.speed_pos x p i).le) (s.speed_pos x p 0)

theorem costate (s : Strip) (x p : V) (i : I) :
    s.force x (lateral p) (vertical p) p i * vertical p i = -s.drift x p i := by
  have hu := unit p i
  rw [lateral_apply] at hu
  simp only [force,drift,tilt,ContinuousMap.add_apply,ContinuousMap.neg_apply,
    ContinuousMap.mul_apply,lateral_apply]
  linear_combination -(s.a.onPath x i)*hu

theorem Longest.vertical_rate (h : s.Longest x p) :
    Rate (vertical p) (lateral p * vertical p * s.drift x p) := by
  apply h.law.rate.vertical_change.eq
  intro i
  simp only [ContinuousMap.neg_apply,ContinuousMap.mul_apply]
  linear_combination -(lateral p i*vertical p i)*s.costate x p i

end Strip

end
end Tidal.Focus
