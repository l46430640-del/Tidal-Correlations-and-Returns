import Tidal.Areal.Column

open Set Filter Topology Real
namespace Tidal.Areal
noncomputable section
open Turn State Flux MeasureTheory
open scoped Classical

/-! Two ways to specify a radial datum. The time sections use n,
the zero section uses log n. -/

open Tidal.Generic

def crossing (u : Screen) : State := ![u 0,0,u 1,u 2,u 3]
def dInit (u : Screen) : Slice := ContinuousLinearMap.pi
  ![0,ContinuousLinearMap.proj 0,ContinuousLinearMap.proj 1,
    (u 2)⁻¹ • ContinuousLinearMap.proj 2,ContinuousLinearMap.proj 3]
def dCross : Slice := ContinuousLinearMap.pi
  ![ContinuousLinearMap.proj 0,0,ContinuousLinearMap.proj 1,
    ContinuousLinearMap.proj 2,ContinuousLinearMap.proj 3]

variable {A : ℝ} {u : Screen}

theorem init_deriv (hu : 0 < u 2) : HasStrictFDerivAt (initial A) (dInit u) u := by
  apply hasStrictFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasStrictFDerivAt_const ..
  · exact hasStrictFDerivAt_apply 0 _
  · exact hasStrictFDerivAt_apply 1 _
  · exact (hasStrictDerivAt_log hu.ne').comp_hasStrictFDerivAt (𝕜 := ℝ)
      (f := fun z : Screen => z 2) u (hasStrictFDerivAt_apply 2 u)
  exact hasStrictFDerivAt_apply 3 _

theorem cross_deriv (u : Screen) : HasStrictFDerivAt crossing dCross u := by
  apply hasStrictFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasStrictFDerivAt_apply 0 _
  · exact hasStrictFDerivAt_const ..
  · exact hasStrictFDerivAt_apply 1 _
  · exact hasStrictFDerivAt_apply 2 _
  exact hasStrictFDerivAt_apply 3 _

theorem init_det (hu : 0 < u 2) (A : ℝ) :
    (column (field (initial A u)) (dInit u)).det = 1 := by
  have h : minor 0 (dInit u) = Matrix.diagonal ![1,1,(u 2)⁻¹,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [minor,dInit]
  rw [volume_column _ _ 0 (fun _ => rfl),h,Matrix.det_diagonal]
  simp [field,n,initial,exp_log hu,Fin.prod_univ_succ,hu.ne']

theorem cross_det (u : Screen) :
    (column (field (crossing u)) dCross).det = -u 1 := by
  have h : minor 1 dCross = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [volume_column _ _ 1 (fun _ => rfl),h]
  simp [field,crossing]

theorem init_inj {v : Screen} (hu : 0 < u 2) (hv : 0 < v 2)
    (h : initial A u = initial A v) : u = v := by
  have he (i : Fin 5) := congrFun h i
  ext i
  fin_cases i
  · exact he 1
  · exact he 2
  · exact log_injOn_pos hu hv (he 3)
  exact he 4

theorem cross_inj : Function.Injective crossing := by
  intro u v h
  ext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 2
  · exact congrFun h 3
  exact congrFun h 4

end
end Tidal.Areal
