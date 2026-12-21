import Tidal.Hodge.Volume

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Hodge
noncomputable section
open scoped NNReal

open Tidal.Frame Axis Tides
open scoped Matrix
variable {C D : Axis → Axis → Axis → Axis → ℝ} {M N : Mat}

/-- Four real blocks in the ordered pairs (i,0) and (j,k). -/
structure Represents (C : Tensor) (M : Mat) : Prop extends Skew C where
  time : ∀ i j, C (space i) O (space j) O = (M i j).re
  left : ∀ i j, C (plus i) (minus i) (space j) O = -(M i j).im
  right : ∀ i j, C (space i) O (plus j) (minus j) = -(M i j).im
  spatial : ∀ i j, C (plus i) (minus i) (plus j) (minus j) = -(M i j).re

namespace Represents
variable (h : Represents C M)
include h

theorem hodge : Represents (dual C) ((-Complex.I) • M) := by
  refine ⟨dual_skew h.toSkew,?_,?_,?_,?_⟩ <;> intro i j
  all_goals
    simp only [(blocks h.toSkew i _ _).1,(blocks h.toSkew i _ _).2,h.time,h.left,
      h.right,h.spatial,Matrix.smul_apply,smul_eq_mul,neg_mul,Complex.neg_re,Complex.neg_im,
      Complex.I_mul_re,Complex.I_mul_im,neg_neg]

theorem inner (g : Represents D N) : product C D = 8*(Matrix.trace (M*Nᵀ)).re := by
  rw [reduce h.toSkew g.toSkew]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Complex.re_sum,Complex.mul_re,h.time,h.left,h.right,h.spatial,g.time,g.left,g.right,g.spatial]
  rw [show (8:ℝ) = 4*2 by norm_num,mul_assoc]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem contractions (hs : Mᵀ = M) :
    product C C = 8*(Matrix.trace (M^2)).re ∧
    product C (dual C) = 8*(Matrix.trace (M^2)).im := by
  rw [h.inner h,h.inner h.hodge,Matrix.transpose_smul,hs,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg,sq]
  exact ⟨rfl,rfl⟩

end Represents

end
end Tidal.Hodge
