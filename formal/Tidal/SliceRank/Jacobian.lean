import Tidal.SliceRank.Partial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.SliceRank
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped Classical ComplexConjugate
variable {H n p W J E t θ s x y : ℝ} {z : ℂ} {o : Orbit}

open Complex (I)
open Circuit (wave)

theorem product (z u v : ℂ) (a : ℝ) :
    ((z*u) * conj (-I*z*v/a)).im = ‖z‖^2/a*(u*conj v).re := by
  have hh : (z*u)*conj (-I*z*v/a) = ↑(‖z‖^2/a)*(u*conj v)*I := by
    rw [map_div₀,map_mul,map_mul,map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal,
      Complex.ofReal_div,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring
  rw [hh,Complex.mul_I_im,Complex.re_ofReal_mul]

theorem jacobian (ht : o.a < t) (θ : ℝ) :
    wedge (even o) (odd o) (t,θ) = -(‖factor o t θ‖^2/o.R t *
      ((first o t).eval (wave o t θ)*conj ((second o t).eval (wave o t θ))).re) := by
  have ht' := temporal ht θ
  have hs := spatial_deriv ht.le θ
  have a := time (components o).1 (t := t) (u := θ) ht
    ((Tides.real_deriv ht').congr_of_eventuallyEq
      ((lt_mem_nhds ht).mono fun u hu => by dsimp only; rw [scalar_eq (x := (u,θ)) hu.le]))
  have b := time (components o).2 (t := t) (u := θ) ht
    ((Tides.imag_deriv ht').congr_of_eventuallyEq
      ((lt_mem_nhds ht).mono fun u hu => by dsimp only; rw [scalar_eq (x := (u,θ)) hu.le]))
  have c := angle (components o).1 (t := t) (u := θ) ht
    ((Tides.real_deriv hs).congr_of_eventuallyEq
      (.of_forall fun u => by dsimp only; rw [scalar_eq (x := (t,u)) ht.le]))
  have d := angle (components o).2 (t := t) (u := θ) ht
    ((Tides.imag_deriv hs).congr_of_eventuallyEq
      (.of_forall fun u => by dsimp only; rw [scalar_eq (x := (t,u)) ht.le]))
  rw [wedge,a,b,c,d,← product]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

end
end Tidal.SliceRank
