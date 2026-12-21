import Tidal.Boost.Blocks

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Hodge
noncomputable section
open scoped NNReal

open Tidal.Frame Axis Tides
open scoped Matrix
variable {C D : Axis → Axis → Axis → Axis → ℝ} {M N : Mat}

abbrev Tensor := Axis → Axis → Axis → Axis → ℝ

structure Skew (C : Tensor) : Prop where
  rows : ∀ i j k l, C j i k l = -C i j k l
  columns : ∀ i j k l, C i j l k = -C i j k l

def sumPair (f : Axis → Axis → ℝ) :=
  contract fun i => contract fun j => Frame.sign i*Frame.sign j*f i j

theorem pairs {f : Axis → Axis → ℝ} (h : ∀ i j, f j i = f i j) (e : ∀ i, f i i = 0) :
    sumPair f = 2 * ∑ i, (f (plus i) (minus i) - f (space i) O) := by
  simp [sumPair,contract,Frame.sign,Fin.sum_univ_three,plus,minus,space,e,h X O,h Y O,
    h B O,h X Y,h B X,h Y B]
  ring

/-- Full contraction in the Lorentz metric diag(-1,1,1,1). -/
def product (C D : Tensor) :=
  sumPair fun i j => sumPair fun k l => C i j k l*D i j k l

theorem reduce (h : Skew C) (g : Skew D) :
    product C D = 4*∑ i, ∑ j, (
      C (plus i) (minus i) (plus j) (minus j)*D (plus i) (minus i) (plus j) (minus j)
      - C (plus i) (minus i) (space j) O*D (plus i) (minus i) (space j) O
      - C (space i) O (plus j) (minus j)*D (space i) O (plus j) (minus j)
      + C (space i) O (space j) O*D (space i) O (space j) O) := by
  have inner (i j) : sumPair (fun k l => C i j k l*D i j k l) =
      2*∑ k, (C i j (plus k) (minus k)*D i j (plus k) (minus k) -
        C i j (space k) O*D i j (space k) O) := by
    apply pairs
    · intro k l
      rw [h.columns _ _ k l,g.columns _ _ k l,neg_mul_neg]
    intro k
    rw [show C i j k k = 0 by linarith only [h.columns i j k k], zero_mul]
  unfold product
  rw [pairs]
  · simp only [inner,← mul_sub,← Finset.sum_sub_distrib,← Finset.mul_sum,← mul_assoc]
    rw [show (2:ℝ)*2 = 4 by norm_num]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro i j
    simp only [h.rows i j,g.rows i j,neg_mul_neg]
  intro i
  have he (k l) : C i i k l = 0 := by linarith only [h.rows i i k l]
  simp [sumPair,he,contract]

end
end Tidal.Hodge
