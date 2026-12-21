import Tidal.Circuit.Angle

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Circuit
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Tides Rigidity
variable {o : Orbit} {t θ x y c d b : ℝ} {z : ℂ}

def angle (o : Orbit) (t θ : ℝ) :=
  2*Complex.arg (offset o t θ) - 2*θ + Complex.arg (test o t (wave o t θ))

theorem continuous_angle (ht : o.a ≤ t) : Continuous (angle o t) := by
  have hc := continuous_wave o t
  have he : Continuous (offset o t) := by unfold offset turn; fun_prop
  have hp : Continuous (fun θ => Complex.arg (offset o t θ)) :=
    continuous_iff_continuousAt.mpr fun θ =>
      (Complex.continuousAt_arg (offset_slit o t θ)).comp he.continuousAt
  have hq : Continuous (fun θ => test o t (wave o t θ)) := by unfold test; fun_prop
  have hs : Continuous (fun θ => Complex.arg (test o t (wave o t θ))) :=
    continuous_iff_continuousAt.mpr fun θ =>
      (Complex.continuousAt_arg (slit ht (phase_norm (pose_valid ht θ)).le)).comp
        (f := fun θ => test o t (wave o t θ)) hq.continuousAt
  exact ((continuous_const.mul hp).sub (continuous_const.mul continuous_id)).add hs

theorem winding (o : Orbit) (t θ : ℝ) :
    angle o t (θ+2*π) = angle o t θ-4*π := by
  have he : turn (θ+2*π) = turn θ := by simp [parts]
  rw [angle,angle,offset,offset,period_wave,he]
  ring

theorem multiply (x y : ℝ) : turn (x+y) = turn x*turn y := by
  rw [turn,turn,turn,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem subtract (x y : ℝ) : turn (x-y)*turn y = turn x := by
  rw [← multiply,sub_add_cancel]

theorem reduced (ht : o.a ≤ t) (θ : ℝ) :
    turn (2*Complex.arg (offset o t θ)-2*θ) = wave o t θ^2 := by
  have he : turn (Complex.arg (offset o t θ)) = offset o t θ := by
    simpa only [norm_offset ht,Complex.ofReal_one,one_mul] using!
      Complex.norm_mul_exp_arg_mul_I (offset o t θ)
  apply mul_right_cancel₀ (show turn (2*θ) ≠ 0 from Complex.exp_ne_zero _)
  rw [subtract,two_mul,two_mul,multiply,multiply,he,offset]
  ring

theorem direction (ht : o.a ≤ t) (θ : ℝ) :
    (‖test o t (wave o t θ)‖:ℂ)*turn (angle o t θ) =
      wave o t θ^2*test o t (wave o t θ) := by
  rw [angle,multiply,reduced ht,mul_left_comm]
  exact congrArg (wave o t θ^2*·) (Complex.norm_mul_exp_arg_mul_I _)

end
end Tidal.Circuit
