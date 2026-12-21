import Tidal.Passage.Amplitude

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Surge
variable {a : Train} {i : ℕ} {t θ : ℝ} {o : Orbit}

open Tidal.Tides
open scoped Matrix

def repeated (w : Mat) := -(w 2 2).re

/-- The simple electric eigenspace at a passage, read without a choice of sign. -/
def projector (w : Mat) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
  ((w i j).re+repeated w*(1 : Matrix (Fin 3) (Fin 3) ℝ) i j)/(3*repeated w)

def scaled (w : Mat) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (w i j).im/(2*repeated w)

def inverseSquare (w : Mat) :=
  (scaled w*projector w*(scaled w)ᵀ-projector w) 1 1

theorem normalized_scale (w : Mat) {k : ℝ} (hk : k ≠ 0) :
    projector ((k:ℂ) • w) = projector w ∧ scaled ((k:ℂ) • w) = scaled w := by
  constructor <;> ext i j <;>
    simp only [projector,scaled,repeated,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,
      ← mul_neg,mul_left_comm 3 k,mul_left_comm 2 k,mul_assoc k,← mul_add,
      mul_div_mul_left _ _ hk]

variable {r : Polar}

theorem repeated_eq (hr : r.valid) (hh : r.h = 0) :
    repeated (factored r) = r.P^2+r.J^2 := by
  simp [repeated,(tensors hr hh 2 2).1,axis]

theorem projected (hr : r.valid) (hh : r.h = 0) (i j : Fin 3) :
    projector (factored r) i j = axis r i*axis r j/(r.P^2+r.J^2) := by
  rw [projector,Matrix.of_apply,repeated_eq hr hh,(tensors hr hh i j).1,sub_add_cancel,
    mul_assoc,mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)]

theorem magnetic_row (hr : r.valid) (hh : r.h = 0) (he : 0 < r.P^2+r.J^2) :
    ∑ i, scaled (factored r) 1 i*axis r i = r.ζ*r.C := by
  simp [scaled,repeated_eq hr hh,fun j => (tensors hr hh 1 j).2,Fin.sum_univ_succ,
    axis,B,pencil,Tidal.Frame.Sym.entry]
  field_simp
  ring

theorem amplitude_tensor (hr : r.valid) (hh : r.h = 0) (he : 0 < r.P^2+r.J^2) :
    inverseSquare (factored r) = (r.C^2-r.J^2)/(r.P^2+r.J^2) := by
  let m := scaled (factored r)
  have h : (m * projector (factored r) * mᵀ) 1 1 =
      (∑ i, m 1 i*axis r i)^2/(r.P^2+r.J^2) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,projected hr hh,Finset.sum_mul,
      sq,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hz : r.ζ^2 = 1 := by simpa [hh] using hr.2.2
  rw [inverseSquare,Matrix.sub_apply,h,projected hr hh,magnetic_row hr hh he,
    mul_pow,hz,one_mul,← sub_div]
  simp [axis,sq]

theorem from_matrices (ht : o.a ≤ t) (hh : tilt (o.s t) θ = 0)
    {w : Mat} {c : ℝ} (hc : c ≠ 0)
    (hw : w = (c:ℂ) • observation o t θ) :
    inverseSquare w = (o.amp t)⁻¹ ∧
    projector w 0 0 = acceleration o t θ/curvature o t θ := by
  obtain ⟨ha,hb⟩ := normalized_scale (observation o t θ) hc
  obtain ⟨hp,hm⟩ := normalized_scale (observation o t θ)
    (by have := lapse_pos ht θ; positivity : 4*lapse o t θ^2 ≠ 0)
  rw [hw,inverseSquare,hb,ha,← hm,← hp,observation,← factored_eq (pose_valid ht θ) (lapse_pos ht θ)]
  have he := Surge.positive ht
  constructor
  · rw [← inverseSquare,amplitude_tensor (pose_valid ht θ) hh he]
    simp only [pose,Orbit.amp,inv_div,Orbit.e]
    rw [Orbit.j,mul_pow,mul_pow,cosh_sq]
    ring
  · rw [projected (pose_valid ht θ) hh,acceleration,(axial_rate ht hh).2.2,
      curvature,reading ht hh,div_div_div_cancel_right₀ (by have := o.hpos ht; positivity)]
    simp [pose,axis,Orbit.e,sq]

end
end Tidal.Passage
