import Tidal.Mixing.Branches

open Set Filter Topology Real
namespace Tidal.Mixing
noncomputable section
open BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! A direct contraction of the Lipschitz seminorm. -/

def P (f : ℝ → ℝ) (x : ℝ) := ∑' j, weight j x*f (branch j x)

structure Test (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  unit : MapsTo f I I

def Slope (L : ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ L*|x-y|

variable {x y L : ℝ} {f : ℝ → ℝ}

theorem Test.sum (hf : Test f) (hx : x ∈ I) :
    HasSum (fun j => weight j x*f (branch j x)) (P f x) := by
  apply Summable.hasSum
  apply (total hx).summable.of_nonneg_of_le
  · exact fun j => mul_nonneg (positive hx _).le (hf.unit (branch_mem hx _)).1
  exact fun j => mul_le_of_le_one_right (positive hx _).le (hf.unit (branch_mem hx _)).2

theorem Test.image (hf : Test f) : Test (P f) := by
  refine ⟨Measurable.tsum fun j => (weight_meas j).mul (hf.meas.comp (branch_meas j)),?_⟩
  intro x hx
  refine ⟨tsum_nonneg (fun j => mul_nonneg (positive hx _).le (hf.unit (branch_mem hx _)).1),?_⟩
  exact hasSum_le (fun j =>
    mul_le_of_le_one_right (positive hx _).le (hf.unit (branch_mem hx _)).2) (hf.sum hx) (total hx)

theorem Test.iterated (hf : Test f) (n : ℕ) : Test (P^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.image

theorem Test.centered (hf : Test f) (hx : x ∈ I) (a : ℝ) :
    HasSum (fun j => weight j x*(f (branch j x)-a)) (P f x-a) := by
  simpa only [mul_sub,one_mul] using (hf.sum hx).sub ((total hx).mul_right a)

def travelBound (L x y : ℝ) (j : ℕ) :=
  weight j x*((L*(y-x))/4)+(if j = 0 then weight 0 x*(3*L*(y-x)/4) else 0)

def weightBound (x y : ℝ) (j : ℕ) :=
  weight j y-weight j x + (if j = 0 then 2*(weight 0 x-weight 0 y) else 0) +
    (if j = 1 then weight 1 x-weight 1 y else 0)

theorem travel_sum (hx : x ∈ I) (L y : ℝ) :
    HasSum (travelBound L x y) (L*(y-x)/4 + weight 0 x*(3*L*(y-x)/4)) := by
  simpa only [one_mul] using! ((total hx).mul_right (L*(y-x)/4)).add
    (hasSum_ite_eq (0:ℕ) (weight 0 x*(3*L*(y-x)/4)))

theorem weights_sum (hx : x ∈ I) (hy : y ∈ I) :
    HasSum (weightBound x y) (2*(weight 0 x-weight 0 y)+(weight 1 x-weight 1 y)) := by
  simpa only [sub_self,zero_add] using! (((total hy).sub (total hx)).add
    (hasSum_ite_eq (0:ℕ) (2*(weight 0 x-weight 0 y)))).add
    (hasSum_ite_eq (1:ℕ) (weight 1 x-weight 1 y))

theorem travel_cost (hx : x ∈ I) (hy : y ∈ I) (h : x ≤ y)
    (hL : 0 ≤ L) (hl : Slope L f) (j : ℕ) :
    |weight j x*(f (branch j x)-f (branch j y))| ≤ travelBound L x y j := by
  rw [abs_mul,abs_of_pos (positive hx j)]
  refine (mul_le_mul_of_nonneg_left ((hl _ (branch_mem hx j) _ (branch_mem hy j)).trans
    (mul_le_mul_of_nonneg_left (travel hx hy h j) hL)) (positive hx j).le).trans ?_
  unfold travelBound
  by_cases hj : j = 0
  · subst j; simp only [↓reduceIte]; exact le_of_eq (by ring)
  simp only [if_neg hj,add_zero]
  exact le_of_eq (by ring)

theorem weight_cost (hx : x ∈ I) (hy : y ∈ I) (h : x ≤ y)
    (hL : 0 ≤ L) (hl : Slope L f) (j : ℕ) :
    |(weight j x-weight j y)*(f (branch j y)-f (branch 1 y))| ≤ weightBound x y j*(L/2) := by
  by_cases h1 : j = 1
  · subst j
    simp [weightBound]
  have he : weightBound x y j = |weight j x-weight j y| := by
    unfold weightBound
    by_cases h0 : j = 0
    · subst j; simp [abs_of_nonneg (first_loss hx hy h).1]; ring
    have hj : 2 ≤ j := by omega
    rw [if_neg h0,if_neg h1,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (gain hx hy h hj))]
    ring
  rw [he,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (hl _ (branch_mem hy _) _ (branch_mem hy _)).trans
    ((mul_le_mul_of_nonneg_left (center hy _) hL).trans (by exact le_of_eq (by ring)))

theorem ordered (hf : Test f) (hL : 0 ≤ L) (hl : Slope L f)
    (hx : x ∈ I) (hy : y ∈ I) (h : x ≤ y) :
    |P f x-P f y| ≤ 7/8*L*|x-y| := by
  let a := f (branch 1 y)
  have hsum := (hf.centered hx a).sub (hf.centered hy a)
  rw [sub_sub_sub_cancel_right] at hsum
  rw [← Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  refine (hsum.norm_le_of_bounded ((travel_sum hx L y).add
    ((weights_sum hx hy).mul_right (L/2))) ?_).trans ?_
  · intro j
    rw [Real.norm_eq_abs,show weight j x*(f (branch j x)-a)-weight j y*(f (branch j y)-a) =
      weight j x*(f (branch j x)-f (branch j y)) + (weight j x-weight j y)*(f (branch j y)-a) by ring]
    exact (abs_add_le ..).trans (add_le_add (travel_cost hx hy h hL hl j)
      (weight_cost hx hy h hL hl j))
  have h₁ := mul_le_mul_of_nonneg_right ((first_loss hx hy h).2) hL
  have h₂ := mul_le_mul_of_nonneg_right (first_two hx hy h) hL
  have h₃ := mul_le_mul_of_nonneg_right (small hx) (mul_nonneg hL (sub_nonneg.mpr h))
  linarith only [h₁,h₂,h₃]

theorem contraction (hf : Test f) (hL : 0 ≤ L) (hl : Slope L f) :
    Slope (7/8*L) (P f) := by
  intro x hx y hy
  rcases le_total x y with h|h
  · exact ordered hf hL hl hx hy h
  rw [abs_sub_comm,abs_sub_comm x]
  exact ordered hf hL hl hy hx h

theorem iterate (hf : Test f) (hL : 0 ≤ L) (hl : Slope L f) (n : ℕ) :
    Slope ((7/8)^n*L) (P^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact contraction (hf.iterated _) (by positivity) ih

end
end Tidal.Mixing
