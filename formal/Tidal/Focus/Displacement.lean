import Tidal.Focus.Family
import Tidal.Focus.Adjoint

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

def shift (s : Strip) (X : ℝ → V) (l : ℝ) := s.B.onPath (X l) * deriv X l

theorem Varies.shifted (h : s.Varies x e U X)
    (hu : ∀ᶠ l in 𝓝 (0:ℝ), HasDerivAt U (Y l) l) :
    ∀ᶠ l in 𝓝 (0:ℝ), Rate (s.shift X l) (s.tilt (X l) (U l)*s.shift X l +
      s.N.onPath (X l)*Y l) ∧ s.shift X l 0 = s.B (0,X l 0)*e := by
  filter_upwards [h.travel,h.linearized hu] with l ht hy
  refine ⟨((s.B.along ht.1).mul hy.1).eq ?_,?_⟩
  · intro t
    simp only [shift,tilt,ContinuousMap.mul_apply,ContinuousMap.add_apply,Field.apply,s.rate]
    linear_combination deriv X l t*U l t * s.change (t,X l t) +
      Y l t * s.scale (t,X l t)
  change s.B (0,X l 0)*deriv X l 0 = _
  rw [hy.2]

theorem Varies.diff_shift (h : s.Varies x e U X) :
    DifferentiableAt ℝ (s.shift X) 0 := by
  have hd : ContDiffAt ℝ ∞ (deriv X) 0 :=
    (h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact ((s.B.smooth_path.contDiffAt.comp 0 h.smooth).mul hd).differentiableAt (by simp)

theorem force_eq (s : Strip) (x u v p : V) :
    s.force x u v p + s.tilt x u * p + s.a.onPath x*v = 0 := by
  unfold force
  ring

/-- First variation of the elapsed proper time, in transverse length
rather than angular displacement. -/
def work (s : Strip) (x u v p q w z y : V) :=
  (s.a.onPath x * (v+p*u)+p*s.h.onPath x + q)*y + s.N.onPath x*(z + p*w)

theorem add_boundary {w z : V} (hp : Rate p q) (hy : Rate y (s.tilt x u*y+s.N.onPath x*w))
    (he : p 1 = 0) (hy' : y = s.B.onPath x*g) :
    total (s.N.dx.onPath x*g*v+s.N.onPath x*z) =
      p 0 * y 0 + total (s.work x u v p q w z y) := by
  let A := s.N.dx.onPath x*g*v+s.N.onPath x*z
  have hh : A+(q*y+p*(s.tilt x u*y+s.N.onPath x*w)) = s.work x u v p q w z y := by
    ext i
    simp only [A,hy',work,tilt,ContinuousMap.add_apply,ContinuousMap.mul_apply,Field.apply,s.side]
    ring
  rw [← hh,total_add A,(hp.mul hy).charge,ContinuousMap.mul_apply,ContinuousMap.mul_apply,he]
  unfold A
  ring

end Strip

end
end Tidal.Focus
