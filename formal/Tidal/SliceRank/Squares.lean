import Tidal.SliceRank.Triple

open Set Filter Topology Metric MeasureTheory
namespace Tidal.SliceRank
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped Classical ComplexConjugate
variable {H n p W J E t θ s x y : ℝ} {z : ℂ} {o : Orbit}

def kinetic (H p W J E : ℝ) :=
  4*W^2*p^2 + (2*W*J-(4*H+7*p/2)*p)^2 + p^2*(4*H*p+23*p^2/4+6*E)

def spatial (H b p W J : ℝ) :=
  b*(32*H*p+18*p^2) + 9*(b+p)*(W+J)^2 + (7*b+5*p)*(W^2-J^2) + (2*b+4*p)*p^2

theorem squares (he : E = p^2+J^2) :
    (L H n p W J E).pole =
      (16*(H-n)^2*(H+n)+4*n*(4*n*(H-n)-E))*E + n*kinetic H p W J E +
      E*spatial H (H-n) p W J := by
  rw [he]
  simp only [L,Cubic.pole,radial,dA,dB,dC,kinetic,spatial,evenPart,oddPart]
  ring

theorem radial_pos (hn : 0 < n) (he : E = p^2+J^2) (he' : 0 < E)
    (ht : E < 4*n*(H-n)) (hw : |J| < W) (hp : 0 ≤ p) :
    0 < (L H n p W J E).pole := by
  have hb := pos_of_mul_pos_right (he'.trans ht) (by positivity : 0 ≤ 4*n)
  have hH := hn.trans (sub_pos.mp hb)
  have hf := sub_pos.mpr ht
  have hg : 0 < W^2 - J^2 := sub_pos.mpr (sq_lt_sq' (abs_lt.mp hw).1 (abs_lt.mp hw).2)
  rw [squares he]
  unfold kinetic spatial
  positivity

def slope (H n p W J E : ℝ) :=
  (8*H+18*p)*((H-n)*E+n*p^2)+8*E*W^2+10*E^2+(18*E-8*n*p)*J*W

theorem angular_factor (he : E = p^2+J^2) :
    (M H n p W J E).pole = (W+J)*slope H n p W J E := by
  rw [he]
  simp only [M,Cubic.pole,angular,evenPart,oddPart,slope]
  ring

end
end Tidal.SliceRank
