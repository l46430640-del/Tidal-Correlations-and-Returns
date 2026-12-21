import Tidal.Insertion.Mask
import Tidal.Regularity.Parametric
import Tidal.LongWave.Sequence

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Insertion
noncomputable section
open scoped NNReal

open Real Quadrature Reduced
open scoped ContDiff ENat
variable {g G W : World} {P L t A B E c x y z r d ε F κ θ : ℝ} {o : Turn.Orbit}
  {k j : ℕ} {p : Weaver.Point} {m : Pilot.Charge} {u v : Collar.Piece}
open Homogeneous
variable {w : Turn.State} {ν : ℝ}

def integrand (p : Weaver.Point × ℝ) := sin (p.1.1+p.1.2*p.2)
def primitive (θ ν x : ℝ) := x*AreaWave.integrate integrand (θ,ν*x)

theorem sm_integral : ContDiff ℝ ∞ (AreaWave.integrate integrand) :=
  AreaWave.compact_smooth (by unfold integrand; fun_prop)

theorem integral (θ ν x : ℝ) :
    primitive θ ν x = ∫ t in (0:ℝ)..x, sin (θ+ν*t) := by
  simp only [primitive,AreaWave.integrate,integrand,mul_assoc]
  rw [intervalIntegral.mul_integral_comp_mul_left (f := fun y => sin (θ+ν*y)),
    mul_zero,mul_one]

theorem explicit (hν : ν ≠ 0) (θ x : ℝ) :
    primitive θ ν x = (cos θ-cos (θ+ν*x))/ν := by
  have hd (y : ℝ) (_ : y ∈ uIcc (0:ℝ) x) :
      HasDerivAt (fun t => -cos (θ+ν*t)/ν) (sin (θ+ν*y)) y := by
    apply ((Collar.angle_deriv θ ν y).cos.neg.div_const ν).congr_deriv
    field_simp
  rw [integral,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun t => sin (θ+ν*t))).intervalIntegrable ..)]
  simp only [mul_zero,add_zero]; ring

end
end Tidal.Insertion
