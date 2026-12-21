import Tidal.Focus.Free
import Tidal.Focus.Angle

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

/-- The length variation uses the controls on the unit circle.
Here z is the coordinate displacement. -/
def index (s : Strip) (x p f z : V) :=
  let v := vertical p
  let u := lateral p
  (s.a.dx.onPath x*z*(v+p*u)+p*(s.h.dx.onPath x*z))*(s.B.onPath x*z) -
    s.N.onPath x*(v+p*u)*(f*f)

def firstTerm (s : Strip) (X : ℝ → V) (U W : ℝ → V) (f x p : V) (l : ℝ) :=
  s.work (X l) (U l) (W l) p (s.force x (U 0) (W 0) p)
    (W l*f) (-(U l*f)) (s.shift X l)

theorem Varies.quadratic (h : s.Varies x e U X)
    (hu : HasDerivAt U (W 0*f) 0) (hv : HasDerivAt W (-(U 0*f)) 0)
    (ha : U 0 = lateral p) (hb : W 0 = vertical p) :
    HasDerivAt (s.firstTerm X U W f x p) (s.index x p f (deriv X 0)) 0 := by
  have hd := h.changes.self_of_nhds
  have h₁ := (((s.a.change hd).mul (hv.add (hu.const_mul p))).add
    ((s.h.change hd).const_mul p)).add_const (s.force x (U 0) (W 0) p)
  have h₂ := ((hu.mul_const f).neg).add ((hv.mul_const f).const_mul p)
  apply ((h₁.mul h.diff_shift.hasDerivAt).add ((s.N.change hd).mul h₂)).congr_deriv
  simp only [Pi.add_apply,Pi.mul_apply,Pi.neg_apply,h.initial,cancel,zero_mul,add_zero,ha,hb,shift,index]
  have he : lateral p = p*vertical p := rfl
  rw [he]
  ring

end Strip

end
end Tidal.Focus
