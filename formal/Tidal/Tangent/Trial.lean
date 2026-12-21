import Tidal.Tangent.Arc
import Tidal.Tangent.Error

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

theorem path_value (hw : TangentShape V W) (H : Mat) (s : ℝ) :
    principal W (path V H t s-V) = (breadth t s:ℂ)*principal W H := by
  rw [principal,path,along,normal,mul_sub,mul_add,mul_sub,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.trace_sub,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,
    hw.hermitian,smul_zero,smul_eq_mul,principal]
  ring

def curve (M H : Mat) (t : ℂ) (s : ℝ) :=
  (angle t:ℂ)*invariant M+(tilt t s:ℂ)*invariant H

variable (h : Ray M V t) (hw : TangentShape V W) (hh : Optimal M V W t H)
include h hw hh

theorem trial_value (hs : 0 < s) (ht : 0 < tilt t s) :
    leading V W (path V H t s) s = 6*tilt t s*‖principal W H‖^2 / ‖curve M H t s‖^3 := by
  rw [leading,path_value hw,q_path h hh hs ht,norm_mul,norm_mul,mul_pow,mul_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,
    abs_of_pos hs,breadth,sq_sqrt (mul_pos hs ht).le,curve]
  rw [← mul_div_assoc,show s^2*(6*(s*tilt t s*‖principal W H‖^2)) =
    s^3*(6*tilt t s*‖principal W H‖^2) from by ring,mul_div_mul_left _ _ (pow_pos hs 3).ne']

theorem trial_limit :
    Tendsto (fun s => leading V W (path V H t s) s) (𝓝[>] 0) (𝓝 (gain M W t)) := by
  have ht : Continuous (tilt t) := by unfold tilt;fun_prop
  have hc : Continuous (curve M H t) := by unfold curve;fun_prop
  have he : curve M H t 0 = (3/2:ℂ)*invariant M := by
    rw [curve,show tilt t 0 = 1 by simp [tilt],Complex.ofReal_one,one_mul,hh.even]
    push_cast
    ring
  have hn : curve M H t 0 ≠ 0 := by
    rw [he]; exact mul_ne_zero (by norm_num) (norm_pos_iff.mp h.visible)
  have hu := (((ht.tendsto 0).const_mul 6).mul_const (‖principal W H‖^2)).div
    ((hc.tendsto 0).norm.pow 3) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  rw [he,show tilt t 0 = 1 by simp [tilt],mul_one,hh.odd] at hu
  apply (hu.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [Critical.small,narrow t] with s hs ht
  exact (trial_value h hw hh hs.1 ht).symm

end
end Tidal.Tangent
