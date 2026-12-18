import Tidal.Precision.Arc

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical

/-! A conic on the quadric tr(W^2)=0. At a singular point of the
parametrization the chord suffices instead. -/

open Polynomial
variable {M V D : Mat}

private def axis : Mat := !![1,0,0; 0,-1,0; 0,0,0]
private def pole : Mat := !![0,3,4; 3,0,5*Complex.I; 4,5*Complex.I,0]

private theorem anchors :
    Tide axis ∧ Tide pole ∧ invariant axis = 2 ∧ invariant pole = 0 ∧
      Matrix.trace (axis*pole) = 0 ∧ Matrix.trace (pole^3) ≠ 0 := by
  have ha : axisᵀ = axis := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hb : poleᵀ = pole := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨⟨ha,?_⟩,⟨hb,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [axis,pole,invariant,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ,
      pow_succ,Complex.ext_iff]

private def reflect {R : Type} [CommRing R] (V D : Square R) : Square R :=
  (2*Matrix.trace (V*D)) • V - Matrix.trace (V^2) • D

private theorem arc_reflect (A B : Arc) (z : ℂ) :
    atArg (reflect A B) z = reflect (atArg A z) (atArg B z) := by
  rw [reflect,atArg,map_sub]
  change atArg _ z - atArg _ z = _
  rw [arc_smul,arc_smul,eval_mul,eval_ofNat,arc_trace,arc_trace,reflect]
  simp only [atArg,map_mul,map_pow]

private theorem reflects (hv : Tide V) (hd : Tide D) (he : invariant D = 0) :
    Tide (reflect V D) ∧ invariant (reflect V D) = 0 := by
  refine ⟨(hv.scale _).sub (hd.scale _),?_⟩
  change invariant ((2*Matrix.trace (V*D)) • V - invariant V • D) = 0
  rw [invariant_sub,invariant_smul,invariant_smul,he,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  ring

private theorem chord (hv : invariant V = 0) (hd : invariant D = 0)
    (ht : Matrix.trace (V*D) = 0) (z : ℂ) : invariant (atArg (line V D) z) = 0 := by
  rw [line_at,← sub_neg_eq_add,← neg_smul,invariant_sub,invariant_smul,invariant_smul,
    hv,hd,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,ht]
  simp

theorem null_arc (h : Tide V) (hv : invariant V = 0) :
    ∃ A : Arc, atArg A 0 = V ∧ Matrix.trace (atArg A 1 ^ 3) ≠ 0 ∧
      ∀ z, Tide (atArg A z) ∧ invariant (atArg A z) = 0 := by
  obtain ⟨ha,hp,hs,h0,ho,hn⟩ := anchors
  by_cases hc : Matrix.trace (V*pole) = 0
  · exact ⟨line V pole,line_start _ _,by simpa using hn,fun z =>
      ⟨h.line hp _,chord hv h0 hc _⟩⟩
  let a := 2*Matrix.trace (V*pole)
  have hd : a ≠ 0 := mul_ne_zero two_ne_zero hc
  let A := C (a⁻¹) • reflect (line V axis) (fixed pole)
  have he (z) : atArg A z = a⁻¹ • reflect (atArg (line V axis) z) pole := by
    unfold A
    rw [arc_smul,eval_C,arc_reflect,fixed_at]
  refine ⟨A,?_,?_,fun z => ?_⟩
  · rw [he,line_start,reflect,show Matrix.trace (V^2) = 0 from hv,zero_smul,sub_zero,
      smul_smul,inv_mul_cancel₀ hd,one_smul]
  · rw [he,line_end,reflect,ho,mul_zero,zero_smul,zero_sub,show Matrix.trace (axis^2) = 2 from hs,
      ← neg_smul,smul_smul,smul_pow,Matrix.trace_smul,smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (inv_ne_zero hd) (neg_ne_zero.mpr two_ne_zero))) hn
  rw [he]
  obtain ⟨ht,hu⟩ := reflects (h.line ha z) hp h0
  exact ⟨ht.scale _,by rw [invariant_smul,hu,mul_zero]⟩

end
end Tidal.Precision
