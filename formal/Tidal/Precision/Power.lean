import Tidal.Precision.Outside

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical

variable {M N : Mat}

def invariant (M : Mat) := Matrix.trace (M^2)
def contrast (M : Mat) := ‖invariant M‖ / power M

theorem pos (M : Mat) : 0 ≤ power M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem vanishes (h : power M = 0) : M = 0 := by
  rw [power,Finset.sum_eq_zero_iff_of_nonneg (f := fun i => ∑ j, Complex.normSq (M i j))
    (fun i _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)] at h
  ext i j
  have hi := h i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (f := fun j => Complex.normSq (M i j)) (fun _ _ => Complex.normSq_nonneg _)] at hi
  exact Complex.normSq_eq_zero.mp (hi j (Finset.mem_univ j))

theorem shadow (M : Mat) : ‖invariant M‖ ≤ power M := by
  have h := norm_sum_le Finset.univ fun i : Fin 3 =>
    ∑ j, M i j*M j i
  simp only [invariant,sq,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine h.trans (le_trans (b := ∑ i, ∑ j, (Complex.normSq (M i j)+Complex.normSq (M j i))/2)
    (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => ?_) ?_)
  · rw [norm_mul,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖M i j‖-‖M j i‖)]
  simp only [← Finset.sum_div,Finset.sum_add_distrib,power]
  rw [Finset.sum_comm (f := fun i j => Complex.normSq (M j i))]
  exact le_of_eq (by ring)

theorem Tide.adjoint (h : Tide M) : Tide Mᴴ := by
  constructor
  · rw [Matrix.conjTranspose_transpose,← Matrix.transpose_conjTranspose,h.sym]
  rw [Matrix.trace_conjTranspose,h.free,star_zero]

theorem Tide.scale (h : Tide M) (z : ℂ) : Tide (z • M) :=
  ⟨by rw [Matrix.transpose_smul,h.sym],by rw [Matrix.trace_smul,h.free,smul_zero]⟩

theorem Tide.sub (h : Tide M) (g : Tide N) : Tide (M-N) :=
  ⟨by rw [Matrix.transpose_sub,h.sym,g.sym],by rw [Matrix.trace_sub,h.free,g.free,sub_zero]⟩

theorem adjoint (M : Mat) : invariant Mᴴ = star (invariant M) := by
  rw [invariant,← Matrix.conjTranspose_pow,Matrix.trace_conjTranspose,invariant]

theorem power_adjoint (M : Mat) : power Mᴴ = power M := by
  apply Complex.ofReal_injective
  rw [← trace_power,← trace_power,Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm]

theorem power_smul (t : ℂ) (M : Mat) : power (t • M) = ‖t‖^2 * power M := by
  simp only [power,← Complex.normSq_eq_norm_sq,Matrix.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]

theorem power_sub (M N : Mat) :
    power (M-N) = power M + power N - 2*(Matrix.trace (Mᴴ*N)).re := by
  have hs : Matrix.trace (Nᴴ*M) = star (Matrix.trace (Mᴴ*N)) := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have h := trace_power (M-N)
  rw [Matrix.conjTranspose_sub,sub_mul,mul_sub,mul_sub,
    Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,trace_power,trace_power,hs] at h
  have he := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.star_def,Complex.conj_re,Complex.ofReal_re] at he
  linarith

theorem invariant_sub (M N : Mat) :
    invariant (M-N) = invariant M + invariant N - 2*Matrix.trace (M*N) := by
  simp only [invariant,sq,sub_mul,mul_sub,Matrix.trace_sub]
  rw [Matrix.trace_mul_comm N M]
  ring

theorem invariant_smul (t : ℂ) (M : Mat) : invariant (t • M) = t^2*invariant M := by
  rw [invariant,smul_pow,Matrix.trace_smul,smul_eq_mul,invariant]

theorem subtract_adjoint (M : Mat) (t : ℂ) :
    invariant (M - t • Mᴴ) =
      invariant M + t^2*star (invariant M) - 2*t*(power M:ℂ) := by
  rw [invariant_sub,invariant_smul,adjoint,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    Matrix.trace_mul_comm M,trace_power,mul_assoc]

end
end Tidal.Precision
