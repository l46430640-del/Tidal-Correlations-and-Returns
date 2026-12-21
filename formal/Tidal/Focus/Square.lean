import Tidal.Focus.Test
import Tidal.Focus.Slope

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

theorem quotient (hx : Rate x f) (hy : Rate y (y*g)) (hp : ∀ i, 0 < y i) :
    Rate (ratio x y hp) (ratio (f-x*g) y hp) := by
  apply rate
  intro i hi
  apply ((hx.at_time i hi).div (hy.at_time i hi) ((Volterra.extend_eq y i).trans_ne
    (hp i).ne')).congr_deriv
  rw [Volterra.extend_eq,Volterra.extend_eq]
  change (f i*y i-x i*(y i*g i))/y i^2 = (f i-x i*g i)/y i
  have := hp i
  field_simp

/-- Separate the trace square from the remaining curvature. -/
theorem square {v u L h a w f r X Y H : ℝ}
    (hu : u^2+v^2 = 1)
    (he : k = v^2*(-H+h*L-h^2+X)-d*(L+2*a*u+h*u^2)-d^2/2)
    (hr : w*r = (X+u*Y)*v^2*f^2 - (w+h*v^2*f)^2) :
    w*(r+3*w) - ((H+Y*u)*v^2+2*h*v^2*u*(h*u+a))*f^2 +
        2*(h*v^2-d)*f*w + (h*v^2-d)*f^2*(L+2*a*u+h*u^2) =
      (d*f-2*w)^2/2 + k*f^2 := by
  rw [he,mul_add,hr]
  linear_combination -(h^2*v^2*f^2)*hu

namespace Strip

def remainder (s : Strip) (l : Field) (d : ℝ) (t z u v : ℝ) :=
  let q := (t,z)
  v^2*(-s.h.dt q+s.h q*l q-s.h q^2+s.C q*s.a.dx q) -
    d*(l q+2*s.a q*u+s.h q*u^2)-d^2/2

def extra (s : Strip) (l : Field) (d : ℝ) (x p : V) : V :=
  ⟨fun i => (d*s.left x p i-2*s.speed x p i)^2/2 +
      s.remainder l d i (x i) (lateral p i) (vertical p i)*(s.left x p i)^2,by
    have h (F : Field) : Continuous (fun i : I => F (i,x i)) := (F.onPath x).continuous
    have hm := (s.left x p).continuous
    have hn := (s.speed x p).continuous
    have hu := (lateral p).continuous
    have hv := (vertical p).continuous
    have hc := (h s.h.dt).neg.add ((h s.h).mul (h l))
    have hr := ((hv.pow 2).mul ((hc.sub ((h s.h).pow 2)).add ((h s.C).mul (h s.a.dx)))).sub
      (continuous_const (y := d) |>.mul (((h l).add
        (((continuous_const (y := (2:ℝ))).mul (h s.a)).mul hu)).add ((h s.h).mul (hu.pow 2))))
    exact ((((continuous_const.mul hm).sub (continuous_const.mul hn)).pow 2).div_const 2).add
      ((hr.sub continuous_const).mul (hm.pow 2))⟩

def saving (s : Strip) (l : Field) (d : ℝ) (x p : V) :=
  ratio (s.extra l d x p) (s.speed x p) (s.speed_pos x p)

theorem saving_pos {l : Field}
    (h : ∀ t z u v, u^2+v^2 = 1 → 0 < v → 0 < s.remainder l d t z u v)
    (x p : V) (i : I) : 0 < s.saving l d x p i := by
  apply div_pos _ (s.speed_pos ..)
  change 0 < (d*s.left x p i-2*s.speed x p i)^2/2 +
    s.remainder l d i (x i) (lateral p i) (vertical p i)*(s.left x p i)^2
  have hr := h i (x i) _ _ (unit p i) (positive p i)
  by_cases he : s.left x p i = 0
  · have hs := s.speed_pos x p i
    rw [he,mul_zero,zero_sub,neg_sq]
    positivity
  exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hr (sq_pos_of_ne_zero he))

end Strip

end
end Tidal.Focus
