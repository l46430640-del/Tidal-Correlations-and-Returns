import Tidal.Areal.Equations

open Set Filter Topology Real
namespace Tidal.Areal
noncomputable section
open Turn State Flux Tidal.Generic
open scoped Classical

/-! In the coordinates on an area slice the diagonal entries cancel
in pairs, even though area time depends on the solution. -/

theorem differentiable (T : ℝ) (v : Screen) (h : 0 < v 2) :
    DifferentiableAt ℝ (rate T) v := by
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i <;> simp [rate,initial,State.h,n,j,R,φ] <;> fun_prop (disch := positivity)

theorem diagonal (T : ℝ) (v : Screen) (h : 0 < v 2) (i : Fin 4) :
    LinearMap.toMatrix' (fderiv ℝ (rate T) v).toLinearMap i i =
      ![0,0,exp (v 3)/(2*(v 2)^2),-exp (v 3)/(2*(v 2)^2)] i := by
  have hd := hasDerivAt_pi.mp
    ((show DifferentiableAt ℝ (rate T) (Function.update v i (v i)) by
        rw [Function.update_eq_self]; exact differentiable T v h).hasFDerivAt.comp_hasDerivAt
      (v i) (hasDerivAt_update v i (v i))) i
  simp only [Function.update_eq_self] at hd
  apply hd.unique
  fin_cases i
  · simp [rate]
    exact hasDerivAt_const ..
  · simp [rate]
    exact hasDerivAt_const ..
  · have hv := (hasDerivAt_const (v 2) (-exp (v 3))).div
        ((hasDerivAt_id' (v 2)).const_mul 2) (by positivity)
    simp [rate]
    convert! hv using 1
    field_simp
    norm_num
  · have hv := ((((((hasDerivAt_exp (v 3)).const_add
        ((v 1)^2+(exp (-T)*sinh (v 0))^2)).div_const (4*v 2)).const_add
        (v 2)).const_mul 2).div_const (v 2)).const_sub 4
    simp [rate,State.h,initial,n,j,R,φ,exp_log h]
    convert! hv using 1
    field_simp
    norm_num

theorem divergence (T : ℝ) (v : Screen) (h : 0 < v 2) :
    (LinearMap.toMatrix' (fderiv ℝ (rate T) v).toLinearMap).trace = 0 := by
  simp [Matrix.trace,Matrix.diag,diagonal T v h,Fin.sum_univ_succ,neg_div]

end
end Tidal.Areal
