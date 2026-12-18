import Tidal.Precision.Power

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical

/-! A polynomial matrix arc detects arbitrary amplification arbitrarily
close to a singular tide. All perturbations respect the two linear
constraints; no choice of eigenvectors is involved. -/

open Polynomial

abbrev Square (R : Type) := Matrix (Fin 3) (Fin 3) R
abbrev Arc := Square ℂ[X]
def atArg (A : Arc) (z : ℂ) : Mat := (evalRingHom z).mapMatrix A
def fixed (M : Mat) : Arc := C.mapMatrix M
def line (M N : Mat) : Arc := (1-(X : ℂ[X])) • fixed M + (X : ℂ[X]) • fixed N

theorem fixed_at (M : Mat) (z : ℂ) : atArg (fixed M) z = M := by
  ext i j
  change eval z (C (M i j)) = _
  rw [eval_C]

theorem arc_smul (p : ℂ[X]) (A : Arc) (z : ℂ) :
    atArg (p • A) z = eval z p • atArg A z :=
  Matrix.ext fun i j => map_mul (evalRingHom z) p (A i j)

theorem line_at (M N : Mat) (z : ℂ) : atArg (line M N) z = (1-z) • M + z • N := by
  rw [line,atArg,map_add]
  change atArg _ z + atArg _ z = _
  rw [arc_smul,arc_smul,eval_sub,eval_one,eval_X,fixed_at,fixed_at]

@[simp] theorem line_start (M N : Mat) : atArg (line M N) 0 = M := by
  simp [line_at]

@[simp] theorem line_end (M N : Mat) : atArg (line M N) 1 = N := by
  simp [line_at]

theorem continuous_arc (A : Arc) : Continuous (atArg A) :=
  continuous_matrix fun i j => (A i j).continuous

theorem arc_trace (A : Arc) (z : ℂ) :
    eval z (Matrix.trace A) = Matrix.trace (atArg A z) := by
  change (evalRingHom z) _ = _
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,atArg,RingHom.mapMatrix_apply,Matrix.map_apply]

theorem punctured {A : Arc} {k : ℕ} (h : Matrix.trace (atArg A 1 ^ k) ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), Matrix.trace (atArg A z ^ k) ≠ 0 := by
  let p := Matrix.trace (A^k)
  have he (z) : eval z p = Matrix.trace (atArg A z ^ k) := by
    rw [arc_trace (A^k) z,atArg,map_pow,atArg]
  have hp : p ≠ 0 := by
    intro hp
    exact h (by rw [← he,hp,eval_zero])
  have hc := (p.finite_setOfPred_isRoot hp).sdiff (t := {(0:ℂ)}) |>.isClosed.isOpen_compl
  have ho := hc.mem_nhds (x := 0) (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ho,self_mem_nhdsWithin] with z hz hn
  exact fun hh => hz ⟨(he z).trans hh,hn⟩

variable {M N : Mat}

theorem Tide.add (h : Tide M) (g : Tide N) : Tide (M+N) :=
  ⟨by rw [Matrix.transpose_add,h.sym,g.sym],by rw [Matrix.trace_add,h.free,g.free,zero_add]⟩

theorem Tide.line (h : Tide M) (g : Tide N) (z : ℂ) : Tide (atArg (Precision.line M N) z) := by
  rw [line_at]
  exact (h.scale _).add (g.scale _)

theorem continuous_weight : Continuous (fun W : Mat => weight W) := by
  unfold weight power
  exact Continuous.sqrt (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    Complex.continuous_normSq.comp (continuous_id.matrix_elem i j))

end
end Tidal.Precision
