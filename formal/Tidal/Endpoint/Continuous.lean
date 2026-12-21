import Tidal.Endpoint.Frame

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Endpoint
noncomputable section
open scoped NNReal

open Tidal.Frame LocalWave Strip Tides
open scoped Matrix
variable {q g n b x : ℝ} {w : Wave}

theorem L_continuous : Continuous L := by
  unfold L tr
  simp only [frame,Vacuum.full,Vacuum.form]
  fun_prop

theorem expansion_continuous : Continuous expansion := by
  unfold expansion
  refine Continuous.smul ((continuous_const.mul L_continuous).inv₀
    fun p => mul_ne_zero (by norm_num) (positive p).ne') ?_
  apply continuous_matrix
  intro i j
  have h := L_continuous
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem raw_continuous :
    Continuous (fun p => Matrix.of (W (frame p).u (frame p).b).entry) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [W,E,M,combine,Sym.entry,frame,Vacuum.full,Vacuum.variation,Vacuum.form,
      Complex.mk_eq_add_mul_I] <;> fun_prop

theorem tidal_continuous : Continuous tidal :=
  Continuous.smul (((Complex.continuous_ofReal.comp L_continuous).pow 2).inv₀
    fun p => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (positive p).ne')) raw_continuous

theorem strength_continuous {f : ℂ → ℝ} (hf : Continuous f) :
    Continuous (strength f) := by
  unfold strength
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hf.comp (continuous_id.matrix_elem i j)).pow 2).sqrt

theorem electric_continuous : Continuous electric :=
  (strength_continuous Complex.continuous_re).comp tidal_continuous
theorem magnetic_continuous : Continuous magnetic :=
  (strength_continuous Complex.continuous_im).comp tidal_continuous

theorem index_continuous {p : Probe} (hp : Matrix.trace (tidal p ^ 2) ≠ 0) :
    ContinuousAt index p :=
  (continuous_const.mul (((tidal_continuous.pow 3).matrix_trace).pow 2)).continuousAt.div
    (((tidal_continuous.pow 2).matrix_trace).pow 3).continuousAt (pow_ne_zero _ hp)

end
end Tidal.Endpoint
