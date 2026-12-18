import Tidal.Fluctuation.Cut
import Tidal.Mixing.Operator

open Set Filter Topology Real
namespace Tidal.Fluctuation
noncomputable section
open BianchiIX MeasureTheory Mixing
open scoped ENNReal Classical

variable {x y : ℝ} {n : ℕ}

/-- A bounded differences estimate with an allowance for the
discontinuity of the median test. One application of the backwards
Gauss operator consumes one coordinate, at fixed cost. -/
structure Stable (n : ℕ) (s : ℝ) (f : ℝ → ℝ) : Prop extends Test f where
  bound : ∀ x ∈ J, ∀ y ∈ J,
    |f x-f y| ≤ s*(8*|x-y|+cut x y+hamming n x y)

variable {s : ℝ} {f : ℝ → ℝ}

theorem loss_le (x y : ℝ) : loss x y ≤ 1 := by unfold loss; split <;> norm_num

theorem diam (hx : x ∈ J) (hy : y ∈ J) : |x-y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem Stable.branch_diff (h : Stable (n+1) s f) (hs : 0 ≤ s) (hx : x ∈ J) (i j : ℕ) :
    |f (branch i x)-f (branch j x)| ≤ 10*s := by
  have hi := branch_open hx i
  have hj := branch_open hx j
  have ht := h.bound _ hi _ hj
  rw [hamming_branch hx hx,hamming_self] at ht
  refine ht.trans ?_
  rw [mul_comm 10]
  exact mul_le_mul_of_nonneg_left (by linarith only [diam hi hj,
    (cut_range (branch i x) (branch j x)).2,loss_le (branch i x) (branch j x)]) hs

theorem Stable.cost (hf : Stable (n+1) s f) (hs : 0 ≤ s)
    (hx : x ∈ J) (hy : y ∈ J) (h : x ≤ y) (j : ℕ) :
    |(weight j x-weight j y)*(f (branch j y)-f (branch 1 y))|
      ≤ weightBound x y j*(6*s) := by
  have hx' : x ∈ I := Ioo_subset_Icc_self hx
  have hy' : y ∈ I := Ioo_subset_Icc_self hy
  by_cases h1 : j = 1
  · subst j; simp [weightBound]
  have he : weightBound x y j = |weight j x-weight j y| := by
    unfold weightBound
    by_cases h0 : j = 0
    · subst j; simp [abs_of_nonneg (first_loss hx' hy' h).1]; ring
    have hj : 2 ≤ j := by omega
    rw [if_neg h0,if_neg h1,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (gain hx' hy' h hj))]
    ring
  rw [he,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have ht := hf.bound _ (branch_open hy j) _ (branch_open hy 1)
  rw [hamming_branch hy hy,hamming_self] at ht
  refine ht.trans ?_
  rw [mul_comm 6]
  exact mul_le_mul_of_nonneg_left (by linarith only [center hy' j,
    (cut_range (branch j y) (branch 1 y)).2,loss_le (branch j y) (branch 1 y)]) hs

theorem Stable.travel (hf : Stable (n+1) s f) (hs : 0 ≤ s)
    (hx : x ∈ J) (hy : y ∈ J) (h : x ≤ y) (j : ℕ) :
    |weight j x*(f (branch j x)-f (branch j y))| ≤
      travelBound (8*s) x y j + weight j x*(s*hamming n x y) +
        (if j = 1 then weight 1 x*(2*s*cut x y) else 0) := by
  have hx' : x ∈ I := Ioo_subset_Icc_self hx
  have hy' : y ∈ I := Ioo_subset_Icc_self hy
  have ht := hf.bound _ (branch_open hx j) _ (branch_open hy j)
  have hj := branch_loss hx hy j
  rw [hamming_branch hx hy] at ht
  rw [branch_cut hx hy] at ht hj
  have hu := Mixing.travel hx' hy' h j
  rw [abs_mul,abs_of_pos (positive hx' j)]
  refine (mul_le_mul_of_nonneg_left ht (positive hx' j).le).trans ?_
  unfold travelBound
  have hv := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 8)) hj)
    (mul_nonneg (positive hx' j).le hs)
  by_cases h0 : j = 0
  · subst j
    norm_num at hv ⊢
    linarith only [hv]
  by_cases h1 : j = 1
  · subst j
    norm_num at hv ⊢
    linarith only [hv]
  simp only [if_neg h0,if_neg h1] at hv ⊢
  linarith only [hv]

theorem middle_weight (hx : x ∈ I) : weight 1 x ≤ 1/2 := by
  rw [formula hx]
  push_cast
  have := hx.1
  rw [div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

theorem Stable.ordered (hf : Stable (n+1) s f) (hs : 0 ≤ s)
    (hx : x ∈ J) (hy : y ∈ J) (h : x ≤ y) :
    |P f x-P f y| ≤ s*(8*|x-y|+cut x y+hamming n x y) := by
  have hx' : x ∈ I := Ioo_subset_Icc_self hx
  have hy' : y ∈ I := Ioo_subset_Icc_self hy
  let b := f (branch 1 y)
  have hsum := (hf.centered hx' b).sub (hf.centered hy' b)
  rw [sub_sub_sub_cancel_right] at hsum
  have ht := ((travel_sum hx' (8*s) y).add ((total hx').mul_right (s*hamming n x y))).add
    (hasSum_ite_eq (1:ℕ) (weight 1 x*(2*s*cut x y)))
  rw [← Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  refine (hsum.norm_le_of_bounded (ht.add ((weights_sum hx' hy').mul_right (6*s))) ?_).trans ?_
  · intro j
    rw [Real.norm_eq_abs,show weight j x*(f (branch j x)-b)-weight j y*(f (branch j y)-b) =
      weight j x*(f (branch j x)-f (branch j y)) + (weight j x-weight j y)*(f (branch j y)-b) by ring]
    exact (abs_add_le ..).trans (add_le_add (hf.travel hs hx hy h j) (hf.cost hs hx hy h j))
  have h₁ := mul_le_mul_of_nonneg_right ((first_loss hx' hy' h).2) hs
  have h₂ := mul_le_mul_of_nonneg_right (first_two hx' hy' h) hs
  have h₃ := mul_le_mul_of_nonneg_right (small hx') (mul_nonneg hs (sub_nonneg.mpr h))
  have h₄ := mul_le_mul_of_nonneg_right (middle_weight hx') (mul_nonneg hs (cut_range x y).1)
  linarith only [h₁,h₂,h₃,h₄]

theorem Stable.step (hf : Stable (n+1) s f) (hs : 0 ≤ s) : Stable n s (P f) := by
  refine ⟨hf.image,?_⟩
  intro x hx y hy
  rcases le_total x y with h|h
  · exact hf.ordered hs hx hy h
  rw [abs_sub_comm,abs_sub_comm x,cut_symm,hamming_symm]
  exact hf.ordered hs hy hx h

theorem Stable.final (hf : Stable 0 s f) (hs : 0 ≤ s) (hx : x ∈ J) (hy : y ∈ J) :
    |f x-f y| ≤ 9*s := by
  refine (hf.bound _ hx _ hy).trans ?_
  rw [mul_comm 9]
  simp only [hamming,Finset.range_zero,Finset.sum_empty,add_zero]
  exact mul_le_mul_of_nonneg_left (by linarith only [diam hx hy,(cut_range x y).2]) hs

end
end Tidal.Fluctuation
