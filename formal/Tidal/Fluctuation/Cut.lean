import Tidal.Mixing.Kernel
import Tidal.Deviation.Labels

open Set Filter Topology Real
namespace Tidal.Fluctuation
noncomputable section
open BianchiIX MeasureTheory Mixing
open scoped ENNReal Classical

open Deviation (token bit median)

def loss (x y : ℝ) : ℝ := if token x = token y then 0 else 1

def hamming (n : ℕ) (x y : ℝ) :=
  ∑ i ∈ Finset.range n, loss (gaussMap^[i] x) (gaussMap^[i] y)

/-- Include the median itself on both sides of the cut. -/
def cut (x y : ℝ) : ℝ :=
  if (x < median ∧ y < median) ∨ (median < x ∧ median < y) then 0 else 1

variable {x y : ℝ} {n : ℕ}

theorem hamming_nonneg (n : ℕ) (x y : ℝ) : 0 ≤ hamming n x y := by
  apply Finset.sum_nonneg
  intro i _
  unfold loss
  split <;> simp

@[simp] theorem hamming_self (n : ℕ) (x : ℝ) : hamming n x x = 0 := by
  simp [hamming,loss]

theorem hamming_symm (n : ℕ) (x y : ℝ) : hamming n x y = hamming n y x := by
  simp [hamming,loss,eq_comm]

theorem cut_range (x y : ℝ) : cut x y ∈ I := by unfold cut; split <;> simp [I]

theorem cut_symm (x y : ℝ) : cut x y = cut y x := by simp only [cut,and_comm]

theorem mark : 0 < median ∧ median < 1 ∧ 1/median = 2+median := by
  unfold median
  have ht : 1 < √2 := by exact one_lt_sqrt_two
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨by linarith,by nlinarith,?_⟩
  rw [div_eq_iff (by linarith)]
  nlinarith

theorem position (hx : x ∈ J) (j : ℕ) :
    branch j x < median ↔ 2+median < (j:ℝ)+1+x := by
  have ht := mark
  have hu := hx.1
  rw [← ht.2.2,one_div_lt (by linarith) (by positivity)]
  exact Iff.rfl

theorem beyond (hx : x ∈ J) (j : ℕ) :
    median < branch j x ↔ (j:ℝ)+1+x < 2+median := by
  have ht := mark
  have hu := hx.1
  rw [← ht.2.2,lt_one_div (by positivity) (by linarith)]
  exact Iff.rfl

theorem branch_cut (hx : x ∈ J) (hy : y ∈ J) (j : ℕ) :
    cut (branch j x) (branch j y) = if j = 1 then cut x y else 0 := by
  simp only [cut,position hx,position hy,beyond hx,beyond hy]
  obtain ⟨hp,hq,_⟩ := mark
  rcases lt_trichotomy j 1 with h|rfl|h
  · have he : j = 0 := by omega
    subst j
    push_cast
    rw [if_pos (.inr ⟨by linarith [hx.2],by linarith [hy.2]⟩)]
  · simp only [Nat.cast_one,show (1:ℝ)+1=2 by norm_num,add_lt_add_iff_left,if_true,or_comm]
  have hj : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  rw [if_pos (.inl ⟨by linarith [hx.1],by linarith [hy.1]⟩),if_neg h.ne']

theorem branch_gauss (hx : x ∈ J) (j : ℕ) : gaussMap (branch j x) = x := by
  simpa [branch] using gaussMap_gaussInv_nat hx (Nat.le_add_left 1 j)

theorem numeral (hx : x ∈ J) (j : ℕ) :
    Entropy.digit (branch j x) 0 = j+1 := by
  rw [Entropy.digit,Function.iterate_zero_apply,branch,gaussInv,one_div_one_div,add_comm,
    ← Nat.cast_add_one,Nat.floor_add_natCast hx.1.le,Nat.floor_eq_zero.mpr hx.2,zero_add]

theorem branch_loss (hx : x ∈ J) (hy : y ∈ J) (j : ℕ) :
    loss (branch j x) (branch j y) ≤ cut (branch j x) (branch j y) := by
  simp only [loss,cut,token,numeral hx,numeral hy,Prod.mk.injEq,true_and]
  by_cases h : bit (branch j x) = bit (branch j y)
  · rw [if_pos h]; split <;> norm_num
  rw [if_neg h]
  split
  next g =>
    exfalso
    rcases g with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact h (by simp [bit,hl,hr])
    exact h (by simp [bit,hl.not_gt,hr.not_gt])
  exact le_rfl

theorem hamming_branch (hx : x ∈ J) (hy : y ∈ J) (j k n : ℕ) :
    hamming (n+1) (branch j x) (branch k y) =
      loss (branch j x) (branch k y)+hamming n x y := by
  simp only [hamming,Finset.sum_range_succ',Function.iterate_zero_apply,
    Function.iterate_succ_apply,branch_gauss hx,branch_gauss hy,add_comm]

end
end Tidal.Fluctuation
