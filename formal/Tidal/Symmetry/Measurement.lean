import Tidal.Symmetry.Alternating
import Tidal.Symmetry.Scaling
import Tidal.Gauge.Action

open Set Filter Topology Real
namespace Tidal.Symmetry
noncomputable section
open Tidal.Frame Tidal.Vacuum Tidal.Weaver
open Axis
open scoped ContDiff Classical

/-! Full four-index contractions for the moving observer. -/

open Boost Tides
variable {g : Weaver.Metric} {p : Point} {K : ℝ}

/-- Complex electric and magnetic tides in the tetrad e, with no
assumption here that e is the boost of the coordinate axes. -/
def matrix (g : Weaver.Metric) (K : ℝ) (p : Point) (e : Axis → Four) : Mat :=
  let r := applyFour fun i j k l => Frame.sign l * tensor g K p i j k l
  Matrix.of fun i j => ⟨r (e (space i)) (e O) (e O) (e (space j)),
    -r (e (plus i)) (e (minus i)) (e O) (e (space j))⟩

theorem matrix_scale (s : Cylinder g) (hp : 0 < p.1) (hk : 0 < K) (e : Axis → Four) :
    matrix (withTwist g K) K p e = (K:ℂ)^2 • Gauge.measured g p e := by
  ext i j
  apply Complex.ext
  all_goals
    simp only [matrix,Matrix.of_apply,component s hk hp,Gauge.measured,observed,
      Matrix.smul_apply,smul_eq_mul,← Complex.ofReal_pow,← Complex.ofReal_inv,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    ring

theorem unit (g : Weaver.Metric) : withTwist g 1 = g := by
  simp only [withTwist,log_one,sub_zero,div_one]

theorem matrix_eq (s : Cylinder g) (hp : 0 < p.1) (e : Axis → Four) :
    matrix g 1 p e = Gauge.measured g p e := by
  simpa only [unit,Complex.ofReal_one,one_pow,one_smul] using matrix_scale s hp one_pos e

theorem reading (s : Cylinder g) (hp : 0 < p.1) (v : Particle.Velocity) :
    matrix g 1 p (boost v) = Vacuum.reading g p v := matrix_eq s hp _

end
end Tidal.Symmetry
