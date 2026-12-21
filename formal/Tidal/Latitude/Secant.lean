import Tidal.Latitude.Quotient

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

open Sharp
variable {R : Type} [Field R]

def weight (x : R) := x*(1+x)
def slope (x y : R) :=
  let A := weight x
  let B := weight y
  27*(1+x+y)*(A^2*B^2-3*A*B-(A+B))/(4*(1+A)^3*(1+B)^3)

theorem secant (hu : 1 < u) (hv : 1 < v) :
    Ranks.Kasner u-Ranks.Kasner v = (v-u)*slope u v := by
  have ha := zero_lt_one.trans hu
  have hb := zero_lt_one.trans hv
  unfold Ranks.Kasner slope weight
  dsimp
  field_simp
  ring

variable [LinearOrder R] [IsStrictOrderedRing R] {r : R}

theorem nondegenerate (hr : 1 < r) : 0 < slope r r := by
  have hp := zero_lt_one.trans hr
  have hh : 2 < weight r := by unfold weight; nlinarith
  let A := weight r
  have h0 : 0 < A := two_pos.trans hh
  have hu : 0 < A^2*A^2-3*A*A-(A+A) := by
    rw [show A^2*A^2-3*A*A-(A+A) = A*(A-2)*(A+1)^2 by ring]
    exact mul_pos (mul_pos h0 (sub_pos.mpr hh)) (by positivity)
  change 0 < 27*(1+r+r)*(A^2*A^2-3*A*A-(A+A))/(4*(1+A)^3*(1+A)^3)
  positivity

variable {ι : Type} {s : Scale ι} {f g B : ι → ℝ} {x : s.K}

theorem cancel (hf : Read s f x) (hg : Read s g x) (hx : 1 < x)
    (he : Fast s B (fun i => Ranks.Kasner (g i)-Ranks.Kasner (f i))) :
    Fast s B (fun i => f i-g i) := by
  have hd : Read s (fun i => slope (g i) (f i)) (slope x x) := by
    have hp := zero_lt_one.trans hx
    simp only [slope,weight]
    in_residue
  exact Fast.cancel (he.congr ((((Read.one s).lt hg hx).and ((Read.one s).lt hf hx)).mono
    fun _ hi => secant hi.1 hi.2)) hd (nondegenerate hx).ne'

end
end Tidal.Latitude
