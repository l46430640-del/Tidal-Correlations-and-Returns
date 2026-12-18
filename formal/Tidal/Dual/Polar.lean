import Tidal.Torus.Translations
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

open Set Filter Topology Real
namespace Tidal.Dual
noncomputable section
open Tidal.Frame Turn
open scoped Classical

/-! Signed polar coordinates on the dual plane.
The formulas use the positive height Y also at the centre. -/

open scoped UpperHalfPlane

def Y (s x : ℝ) := 1/cone s x
def χ (s x : ℝ) := spin s x*sinh s

theorem pos (s x : ℝ) : 0 < Y s x := one_div_pos.mpr (cone_pos ..)

def map (s x : ℝ) : ℍ := ⟨⟨χ s x,Y s x⟩,pos ..⟩

def time (z : ℍ) := (1+z.re^2+z.im^2)/(2*z.im)
def north (z : ℍ) := time z - 1/z.im
def east (z : ℍ) := z.re/z.im

theorem hyperboloid (s x : ℝ) :
    time (map s x) = cosh s ∧ north (map s x) = cos x*sinh s ∧
    east (map s x) = sin x*sinh s := by
  have hm : time (map s x) = cosh s := by
    change (1+χ s x^2+Y s x^2)/(2*Y s x) = _
    have hp := cone_pos s x
    unfold χ spin Y
    field_simp
    unfold cone
    linear_combination sinh s^2*sin_sq_add_cos_sq x - cosh_sq_sub_sinh_sq s
  refine ⟨hm,?_,?_⟩
  · rw [north,hm]
    change cosh s - 1/Y s x = _
    simp [Y,cone]
  change χ s x/Y s x = _
  have := cone_pos s x
  unfold χ Y spin
  field_simp

theorem norm (z w : ℍ) :
    cosh (dist z w) = time z*time w - north z*north w - east z*east w := by
  rw [UpperHalfPlane.cosh_dist,Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  have hz := z.im_pos
  have hw := w.im_pos
  unfold north time east
  change 1 + ((z.re - w.re)*(z.re - w.re) + (z.im - w.im)*(z.im - w.im))/(2*z.im*w.im) = _
  field_simp
  ring

theorem cosine (s t x y : ℝ) :
    cosh (dist (map s x) (map t y)) = cosh s*cosh t - sinh s*sinh t*cos (x-y) := by
  obtain ⟨a,b,c⟩ := hyperboloid s x
  obtain ⟨d,e,f⟩ := hyperboloid t y
  rw [norm,a,b,c,d,e,f,cos_sub]
  ring

end
end Tidal.Dual
