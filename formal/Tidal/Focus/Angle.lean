import Tidal.Focus.Fields

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}

def sine : Field := ⟨fun z => sin z.2,by fun_prop⟩
def cosine : Field := ⟨fun z => cos z.2,by fun_prop⟩

theorem sine_dx (x : V) : sine.dx.onPath x = cosine.onPath x :=
  ContinuousMap.ext fun t => (Weaver.angular (sine.smooth.differentiable (by simp)
    (t,x t))).unique (hasDerivAt_sin (x t))

theorem cosine_dx (x : V) : cosine.dx.onPath x = -sine.onPath x :=
  ContinuousMap.ext fun t => (Weaver.angular (cosine.smooth.differentiable (by simp)
    (t,x t))).unique (hasDerivAt_cos (x t))

def turn (u v f : V) (a : ℝ) := u*cosine.onPath (a • f)+v*sine.onPath (a • f)
def rest (u v f : V) (a : ℝ) := v*cosine.onPath (a • f)-u*sine.onPath (a • f)

theorem smooth_turn (u v f : V) : ContDiff ℝ ∞ (turn u v f) := by
  have hs := sine.smooth_path
  have hc := cosine.smooth_path
  unfold turn
  fun_prop

theorem laws (u v f : V) (a : ℝ) :
    HasDerivAt (turn u v f) (rest u v f a*f) a ∧ HasDerivAt (rest u v f) (-(turn u v f a*f)) a := by
  have ha : HasDerivAt (fun a : ℝ => a • f) f a := by
    simpa only [one_smul] using! (hasDerivAt_id' a).smul_const f
  have hs := sine.change ha
  have hc := cosine.change ha
  rw [sine_dx] at hs
  rw [cosine_dx] at hc
  constructor
  · apply ((hc.const_mul u).add (hs.const_mul v)).congr_deriv
    unfold rest
    ring
  apply ((hc.const_mul v).sub (hs.const_mul u)).congr_deriv
  unfold turn
  ring

@[simp] theorem turn_zero (u v f : V) : turn u v f 0 = u := by
  ext i; simp [turn,cosine,sine]

@[simp] theorem rest_zero (u v f : V) : rest u v f 0 = v := by
  ext i; simp [rest,cosine,sine]

theorem preserve (u v f : V) (a : ℝ) (i : I) :
    (turn u v f a i)^2+(rest u v f a i)^2 = (u i)^2+(v i)^2 := by
  simp only [turn,rest,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    Field.apply,cosine,sine]
  linear_combination ((u i)^2+(v i)^2)*sin_sq_add_cos_sq ((a • f) i)

end
end Tidal.Focus
