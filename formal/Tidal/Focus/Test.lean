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

def ratio (x y : V) (hy : ∀ i, 0 < y i) : V :=
  ⟨fun i => x i / y i,x.continuous.div y.continuous (fun i => (hy i).ne')⟩

theorem ratio_mul (x y : V) (hy : ∀ i, 0 < y i) (i : I) :
    ratio x y hy i * y i = x i := div_mul_cancel₀ _ (hy i).ne'

namespace Strip

def angle (s : Strip) (x p : V) :=
  ratio (-(s.speed x p+s.h.onPath x*(vertical p*vertical p)*s.left x p))
    (s.N.onPath x) (fun _ => s.pos _)

theorem angle_eq (s : Strip) (x p : V) (i : I) :
    s.N (i,x i)*s.angle x p i =
      -(s.speed x p i+s.h (i,x i)*(vertical p i)^2*s.left x p i) := by
  rw [mul_comm,sq]
  exact ratio_mul ..

theorem Longest.trial (h : s.Longest x p) :
    ∃ z, s.B.onPath x*z = vertical p*s.left x p ∧
      total (s.index x p (s.angle x p) z) ≤ 0 := by
  apply h.test
  apply (h.vertical_rate.mul (s.left_rate x p)).eq
  intro i
  have hu := unit p i
  have ha := s.angle_eq x p i
  simp only [speed,Field.apply,ContinuousMap.mul_apply] at ha
  simp only [tilt,drift,speed,Field.apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    ContinuousMap.neg_apply]
  linear_combination (s.h (i,x i)*vertical p i*s.left x p i)*hu - vertical p i*ha

theorem index_eq (s : Strip) (x p z : V) (hz : s.B.onPath x*z = vertical p*s.left x p)
    (i : I) :
    s.speed x p i * s.index x p (s.angle x p) z i =
      s.C (i,x i)*(s.a.dx (i,x i)+lateral p i*s.h.dx (i,x i))*(vertical p i)^2*(s.left x p i)^2 -
      (s.speed x p i+s.h (i,x i)*(vertical p i)^2*s.left x p i)^2 := by
  have hu : vertical p i*(vertical p i+p i*lateral p i) = 1 := by
    have hh := unit p i
    rw [lateral_apply] at hh ⊢
    linarith only [hh]
  have hh := congrArg (fun y : V => y i) hz
  have ha := congrArg (·^2) (s.angle_eq x p i)
  rw [neg_sq] at ha
  rw [← ha]
  simp only [speed,index,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    Field.apply] at hh ⊢
  let N := s.N (i,x i)
  have hk : N*z i = s.C (i,x i)*(vertical p i*s.left x p i) := by
    unfold N
    rw [← s.scale,← hh]
    ring
  rw [hh]
  have h₁ : vertical p i*p i = lateral p i := mul_comm ..
  dsimp only [N] at hk
  linear_combination
    (N*s.a.dx (i,x i)*z i*vertical p i*s.left x p i -
      N^2*s.angle x p i^2)*hu +
    N*s.h.dx (i,x i)*z i*vertical p i*s.left x p i*h₁ +
    (s.a.dx (i,x i)+lateral p i*s.h.dx (i,x i))*vertical p i*s.left x p i*hk

end Strip

end
end Tidal.Focus
