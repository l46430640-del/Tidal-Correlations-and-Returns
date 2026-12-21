import Tidal.Ribbon.Scale
import Mathlib.LinearAlgebra.Matrix.Block

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ribbon
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave
open scoped ENNReal
variable {C L a b d δ t s u T r A p : ℝ} {x y z : State} {U : Set State}
  {v w : Screen} {D : Datum} {K : Set Datum} {m : ℕ}
open Areal

def tail (v : Screen) : Datum := fun i => v i.succ
def fan (T : ℝ) (v : Screen) := shift (v 0) (launch T (tail v))

def dFan (v : Screen) : Slice := ContinuousLinearMap.pi
  ![ContinuousLinearMap.proj 0,0,
    exp (-v 0) • ContinuousLinearMap.proj 1 +
      v 1 • (exp (-v 0) • (-ContinuousLinearMap.proj 0)),
    (v 2)⁻¹ • ContinuousLinearMap.proj 2 - ContinuousLinearMap.proj 0,
    ContinuousLinearMap.proj 3 - (2:ℝ) • ContinuousLinearMap.proj 0]

theorem fan_deriv (hv : 0 < v 2) (T : ℝ) : HasStrictFDerivAt (fan T) (dFan v) v := by
  apply hasStrictFDerivAt_pi.mpr
  intro i
  have hd (j : Fin 4) := hasStrictFDerivAt_apply (𝕜 := ℝ) j v
  fin_cases i
  · exact (hd 0).const_add T
  · exact hasStrictFDerivAt_const ..
  · exact (hd 0).neg.exp.mul (hd 1)
  · exact ((hasStrictDerivAt_log hv.ne').comp_hasStrictFDerivAt (𝕜 := ℝ)
      (f := fun z : Screen => z 2) v (hd 2)).sub (hd 0)
  exact (hd 3).sub ((hd 0).const_mul 2)

theorem minor_det (v : Screen) : (minor 1 (dFan v)).det = exp (-v 0)*(v 2)⁻¹ := by
  have hl : (minor 1 (dFan v)).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> first | exact (not_lt_of_ge (by decide) hij).elim |
      simp [minor,dFan,Fin.succAbove]
  rw [Matrix.det_of_isLowerTriangular _ hl]
  simp [minor,dFan,Fin.prod_univ_succ,Fin.succAbove]

theorem fan_det (T : ℝ) (v : Screen) :
    (column (State.field (fan T v)) (dFan v)).det = -(exp (-v 0)^2*v 1/(v 2)) := by
  rw [volume_column _ _ 1 (fun _ => rfl),minor_det]
  change (-1:ℝ)^1*(exp (-v 0)*v 1)*_ = _
  rw [div_eq_mul_inv]
  ring

theorem fan_inj (hv : 0 < v 2) (hw : 0 < w 2) (he : fan T v = fan T w) : v = w := by
  have ht : v 0 = w 0 := add_left_cancel (show T+v 0 = T+w 0 from congrFun he 0)
  have hp : exp (-v 0)*v 1 = exp (-w 0)*w 1 := congrFun he 2
  have hn : log (v 2)-v 0 = log (w 2)-w 0 := congrFun he 3
  have hf : v 3-2*v 0 = w 3-2*w 0 := congrFun he 4
  rw [ht] at hp hn hf
  ext i
  fin_cases i
  · exact ht
  · exact mul_left_cancel₀ (exp_pos _).ne' hp
  · exact log_injOn_pos hv hw (sub_left_inj.mp hn)
  exact sub_left_inj.mp hf

end
end Tidal.Ribbon
