import Tidal.Projection.Foot
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

open Polynomial in
theorem nilpotent (hv : Tide V) (hq : invariant V = 0) (hf : Critical.third V = 0) :
    V^3 = 0 := by
  have hc : V.charpoly = X^3 := by
    obtain ⟨m,rfl,ht⟩ := hv.entries
    have hp := Tides.invariants m ht
    rw [invariant,hp.1] at hq
    rw [Critical.third,hp.2] at hf
    have hi := (mul_eq_zero.mp hq).resolve_left (by norm_num)
    have hj := (mul_eq_zero.mp hf).resolve_left (by norm_num)
    apply Polynomial.funext
    intro x
    have he : Matrix.scalar (Fin 3) x = x • (1:Mat) := by
      ext i j : 1
      by_cases hij : i = j <;> simp [Matrix.scalar_apply,hij]
    rw [Matrix.eval_charpoly,he,Tides.characteristic m ht,hi,hj]
    simp
  simpa only [hc,map_pow,aeval_X] using V.aeval_self_charpoly

/-- Remove the component of the cubic derivative parallel to the
quadratic one, in the Hermitian Frobenius product. -/
def beta (V : Mat) := mixed V / (power V:ℂ)
def part (V : Mat) := V^2-beta V • V

structure TangentShape (V W : Mat) : Prop where
  tide : Tide W
  positive : 0 < power W
  null : invariant W = 0
  bilinear : Matrix.trace (W*V) = 0
  hermitian : Matrix.trace (W*Vᴴ) = 0

theorem part_shape (hv : Tide V) (hq : invariant V = 0) (hf : Critical.third V = 0)
    (hb : mixed V ≠ 0) : TangentShape V (part V) := by
  have hc := nilpotent hv hq hf
  have hn : V ≠ 0 := by intro h; simp [h,mixed] at hb
  have hp := (pos V).lt_of_ne (fun h => hn (vanishes h.symm))
  have hh := Complex.ofReal_ne_zero.mpr hp.ne'
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Tide.sub ⟨by rw [Matrix.transpose_pow,hv.sym],hq⟩ (hv.scale _)
  · apply (pos _).lt_of_ne
    intro he
    have hw := sub_eq_zero.mp (show V^2 - beta V • V = 0 from vanishes he.symm)
    have hz : beta V ≠ 0 := div_ne_zero hb hh
    rw [pow_succ V 2,hw,Matrix.smul_mul,← sq,hw,smul_eq_zero] at hc
    exact (smul_ne_zero hz hn) (hc.resolve_left hz)
  · rw [part,invariant_sub,invariant_smul,hq,Matrix.mul_smul,Matrix.trace_smul,
      ← pow_succ,hc,invariant,← pow_mul,show 2*2 = 3+1 from rfl,pow_succ,hc]
    simp
  · rw [part,sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,← sq,
      ← pow_succ,hc,← invariant,hq]
    simp
  rw [part,sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
    Matrix.trace_mul_comm V,Optics.trace_power,beta,div_mul_cancel₀ _ hh,mixed,sub_self]

end
end Tidal.Tangent
