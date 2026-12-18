import Tidal.Return.Initial
import BianchiIX.Analysis.ODELocalFlow
import BianchiIX.Analysis.DeterminantEvolution
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Topology.Algebra.Module.Determinant

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! Lambda time in logarithmic coordinates has zero divergence. -/

abbrev Tangent := State →L[ℝ] State
def mat (D : Tangent) : Matrix (Fin 5) (Fin 5) ℝ := LinearMap.toMatrix' D.toLinearMap

theorem mat_apply (D : Tangent) (i j : Fin 5) : mat D i j = D (Pi.single j 1) i := rfl

theorem mat_det (D : Tangent) : (mat D).det = D.det := LinearMap.det_toMatrix' D.toLinearMap

theorem mat_comp (D J : Tangent) : mat (D.comp J) = mat D * mat J :=
  LinearMap.toMatrix'_comp D.toLinearMap J.toLinearMap

theorem det_comp (D J : Tangent) : (D.comp J).det = D.det * J.det := by
  rw [← mat_det,mat_comp,Matrix.det_mul,mat_det,mat_det]

theorem jac_diagonal (x : State) (i : Fin 5) :
    mat (fderiv ℝ field x) i i = ![0,0,0,φ x/(2*n x),-φ x/(2*n x)] i := by
  have hd := hasDerivAt_pi.mp
    (((smooth (k := 1)).differentiable (by norm_num) (Function.update x i (x i))).hasFDerivAt.comp_hasDerivAt
      (x i) (hasDerivAt_update x i (x i))) i
  simp only [Function.update_eq_self] at hd
  rw [mat_apply]
  apply hd.unique
  fin_cases i
  · simpa [field,n] using hasDerivAt_const (x 0) (n x)
  · simpa [field] using hasDerivAt_const (x 1) (x 2)
  · simp [field,R]
    exact hasDerivAt_const ..
  · have hv := (hasDerivAt_const (x 3) (-φ x)).div (((hasDerivAt_id' (x 3)).exp).const_mul 2)
      (by positivity)
    simp [field,n,φ]
    simp [φ] at hv
    convert hv using 1
    all_goals first | rfl | field_simp
  · have hv := (((((hasDerivAt_id' (x 4)).exp.const_add ((x 2)^2+j x^2)).div_const
      (4*n x)).const_add (n x)).const_mul 2).const_sub (4*n x)
    simp [field,h,n,φ,j,R]
    simp [n,j,R] at hv
    convert hv using 1
    ring

theorem divergence (x : State) : (mat (fderiv ℝ field x)).trace = 0 := by
  simp [Matrix.trace,Matrix.diag,jac_diagonal,Fin.sum_univ_succ,neg_div]

theorem constant_det {J : ℝ → Tangent} {t : ℝ} {x : State}
    (hJ : HasDerivAt J ((fderiv ℝ field x).comp (J t)) t) :
    HasDerivAt (fun s => (J s).det) 0 t := by
  have hd : HasDerivAt (fun s => mat (J s)) (mat (fderiv ℝ field x) * mat (J t)) t := by
    rw [← mat_comp]
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    have hh := hasDerivAt_pi.mp (hJ.clm_apply (hasDerivAt_const t (Pi.single j (1 : ℝ)))) i
    simpa only [mat_apply,ContinuousLinearMap.map_zero,add_zero] using hh
  simpa only [mat_det,divergence,zero_mul] using BianchiIX.hasDerivAt_matrix_det_of_mul hd

end
end Tidal.Flux
