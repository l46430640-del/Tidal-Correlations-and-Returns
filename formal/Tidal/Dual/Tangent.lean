import Tidal.Dual.Polar

open Set Filter Topology Real
namespace Tidal.Dual
noncomputable section
open Tidal.Frame Turn
open scoped Classical

/-! Components in the orthonormal coframe (dY/Y, dχ/Y).
No angular velocity is divided by the signed radius. -/

def vert (s x p w : ℝ) := -tilt s x*p - spin s x*sinh s*w
def horiz (s x p w : ℝ) := spin s x*p - tilt s x*sinh s*w

variable {s x : ℝ → ℝ} {p w t : ℝ}

theorem height (hs : HasDerivAt s p t) (hx : HasDerivAt x w t) :
    HasDerivAt (fun u => Y (s u) (x u))
      (Y (s t) (x t)*vert (s t) (x t) p w) t := by
  have h := cone_pos (s t) (x t)
  convert! (hasDerivAt_const t (1:ℝ)).div (dcone hs hx) h.ne' using 1
  simp only [Y,vert,tilt,spin]
  field_simp
  ring

theorem potential (hs : HasDerivAt s p t) (hx : HasDerivAt x w t) :
    HasDerivAt (fun u => χ (s u) (x u))
      (Y (s t) (x t)*horiz (s t) (x t) p w) t := by
  convert! (dspin hs hx).mul hs.sinh using 1
  dsimp only [horiz,Y]
  rw [div_eq_mul_inv (w*_),← one_div]
  rw [cone_inverse]
  ring

theorem pullback (s x p w a b : ℝ) :
    vert s x p w*vert s x a b + horiz s x p w*horiz s x a b =
      p*a + sinh s^2*w*b := by
  unfold vert horiz
  linear_combination (p*a+sinh s^2*w*b)*angle_unit s x

theorem speed (hs : HasDerivAt s p t) (hx : HasDerivAt x w t) :
    let Yt := Y (s t) (x t)
    ((deriv (fun u => Y (s u) (x u)) t)^2 + (deriv (fun u => χ (s u) (x u)) t)^2) /
      Yt^2 = p^2+sinh (s t)^2*w^2 := by
  dsimp only
  rw [(height hs hx).deriv,(potential hs hx).deriv]
  have := pos (s t) (x t)
  field_simp
  linear_combination pullback (s t) (x t) p w p w

end
end Tidal.Dual
