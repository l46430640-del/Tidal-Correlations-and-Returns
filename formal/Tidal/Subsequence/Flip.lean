import Tidal.Subsequence.Conditional

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Mixing Fluctuation
open Deviation (Pair bit mbit invariant median)
open scoped ENNReal Classical

/-! Reveal the next bit, then average over its hidden digit. For a
tail of possible digits, the sum of a branch and its successor
has exactly computable mean: the numerator telescopes as squares. -/

variable {x : ℝ}

theorem flip_yes (hx : x ∈ J) (h : bit x = true) :
    chance false x = 2/(3+x) := by
  have hh : x < median := of_decide_eq_true h
  have := hx.1
  rw [head_chance hx,if_pos hh.le,weight,weight,sub_add_sub_cancel]
  norm_num [tail]
  field_simp
  ring

theorem flip_no (hx : x ∈ J) (h : median < x) :
    chance true x = (1+x)/(2+x) := by
  have he := chance_sum x
  rw [head_chance hx,if_neg h.not_ge,zero (Ioo_subset_Icc_self hx)] at he
  have := hx.1
  field_simp at he ⊢
  linarith

def firstYes (x : ℝ) : ℕ := if x ≤ median then 2 else 1

theorem yes_branch (hx : x ∈ J) (j : ℕ) :
    bit (branch j x) = true ↔ firstYes x ≤ j := by
  rw [← Bool.not_eq_false,false_branch hx,firstYes]
  split <;> rename_i h <;> simp [h] <;> omega

theorem tail_pair (hx : x ∈ J) :
    chance true x = tail (firstYes x) x ∧
    branch (firstYes x) x ∈ Icc (1/4:ℝ) (1/2) := by
  have he := chance_sum x
  rw [head_chance hx,weight,weight] at he
  rw [firstYes]
  have := hx.1
  have ht : tail 0 x = 1 := by norm_num [tail,div_self (by linarith : 1+x ≠ 0)]
  split <;> rename_i h <;> simp only [h,ite_true,ite_false] at he <;>
    refine ⟨by linarith,?_⟩ <;> norm_num [branch,gaussInv] <;> constructor <;>
    field_simp <;> linarith [hx.2]

theorem avg_inverse (hx : x ∈ J) :
    HasSum (fun j => weight j x * flag true (branch j x) * (branch j x+branch (j+1) x))
      (chance true x * branch (firstYes x) x) := by
  let k := firstYes x
  let F := fun j => tail j x * branch j x
  let g := fun j => weight j x * flag true (branch j x) * (branch j x+branch (j+1) x)
  have h0 : ∑ j ∈ Finset.range k, g j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hn : ¬ firstYes x ≤ j := (Finset.mem_range.mp hj).not_ge
    simp [g,flag,yes_branch hx,hn]
  have h1 : HasSum (fun i => g (i+k)) (F k) := by
    have hi : x ∈ I := Ioo_subset_Icc_self hx
    have hp : ∀ i, 0 ≤ g (i+k) := fun i =>
      mul_nonneg (mul_nonneg (positive hi _).le ((flag_test true).unit (branch_mem hi _)).1)
        (add_nonneg (branch_mem hi _).1 (branch_mem hi _).1)
    rw [hasSum_iff_tendsto_nat_of_nonneg hp]
    have he (i : ℕ) : g (i+k) = F (i+k) - F (i+1+k) := by
      have h : firstYes x ≤ i+k := Nat.le_add_left ..
      rw [show i+1+k = i+k+1 by omega]
      simp only [g,flag,yes_branch hx,h,if_true]
      simp only [F,weight,branch,gaussInv,tail,div_eq_mul_inv]
      ring
    simp_rw [he,Finset.sum_range_sub' (fun i => F (i+k)),zero_add]
    have ht : Tendsto (fun i : ℕ => ((i+k:ℕ):ℝ)+1+x) atTop atTop := by
      apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
      intro i
      push_cast
      linarith [hx.1,Nat.cast_nonneg (α := ℝ) k]
    have hu : Tendsto (fun i : ℕ => F (i+k)) atTop (𝓝 0) := by
      simpa [F,tail,branch,gaussInv] using (tendsto_const_nhds (x := 1+x) |>.div_atTop ht).mul
        (tendsto_const_nhds (x := 1) |>.div_atTop ht)
    simpa using tendsto_const_nhds (x := F k) |>.sub hu
  rw [(tail_pair hx).1]
  simpa only [h0,zero_add] using h1.sum_range_add

def passes (b : Bool) (x : ℝ) := flag b x * chance (!b) x

theorem passes_test (b : Bool) : Test (passes b) := by
  refine ⟨(flag_test b).meas.mul (m_chance _),fun x _ => ?_⟩
  unfold passes flag
  split
  · simpa using chance_mem (!b) x
  simp [I]

theorem tail_flip (hx : x ∈ J) :
    P (passes true) x ∈ Icc (3/5*chance true x) (13/20*chance true x) := by
  have hi : x ∈ I := Ioo_subset_Icc_self hx
  have hh := (passes_test true).sum hi
  have hg := (flag_test true).sum hi
  rw [show P (flag true) x = chance true x by simp [chance,hx]] at hg
  have ha := avg_inverse hx
  have hb := mul_le_mul_of_nonneg_left (tail_pair hx).2.1 (chance_mem true x).1
  have hc := mul_le_mul_of_nonneg_left (tail_pair hx).2.2 (chance_mem true x).1
  have he (j : ℕ) (hj : bit (branch j x) = true) :
      let u := branch j x
      let v := branch (j+1) x
      2/3-(u+v)/8 ≤ chance false u ∧ chance false u ≤ 2/3-(u+v)/12 := by
    dsimp only
    have h : branch (j+1) x = branch j x/(1+branch j x) := by
      unfold branch gaussInv
      push_cast
      have := hx.1
      field_simp
      ring
    rw [flip_yes (branch_open hx j) hj,h]
    obtain ⟨hu,hv⟩ := branch_open hx j
    generalize branch j x = u at *
    constructor <;> field_simp <;>
      nlinarith [mul_nonneg hu.le (sq_nonneg (u-1)),mul_le_mul_of_nonneg_right hv.le (sq_nonneg u)]
  constructor
  · have ht : 2/3*chance true x - chance true x * branch (firstYes x) x / 8 ≤ P (passes true) x := by
      apply hasSum_le _ ((hg.mul_left (2/3)).sub (ha.div_const 8)) hh
      intro j
      by_cases hj : bit (branch j x) = true
      · simp only [passes,flag,hj,if_true,one_mul,mul_one,Bool.not_true]
        linarith only [mul_le_mul_of_nonneg_left (he j hj).1 (positive hi j).le]
      simp [passes,flag,hj]
    linarith only [ht,hc,(chance_mem true x).1]
  have ht : P (passes true) x ≤ 2/3*chance true x - chance true x * branch (firstYes x) x / 12 := by
    apply hasSum_le _ hh ((hg.mul_left (2/3)).sub (ha.div_const 12))
    intro j
    by_cases hj : bit (branch j x) = true
    · simp only [passes,flag,hj,if_true,one_mul,mul_one,Bool.not_true]
      linarith only [mul_le_mul_of_nonneg_left (he j hj).2 (positive hi j).le]
    simp [passes,flag,hj]
  linarith only [ht,hb,(chance_mem true x).1]

theorem near_flip (hx : x ∈ J) (hn : x ≠ median) :
    P (passes false) x ∈ Icc (3/5*chance false x) (13/20*chance false x) := by
  have hi : x ∈ I := Ioo_subset_Icc_self hx
  have ht := ((passes_test false).sum hi).unique (first_two hx (chance true))
  have h0 : median < branch 0 x := by
    rw [← one_div_lt_one_div (branch_open hx 0).1 mark.1,mark.2.2]
    simp [branch,gaussInv]
    linarith [mark.1,hx.2]
  have hp := hx.1
  rw [ht,flip_no (branch_open hx 0) h0,head_chance hx,zero hi]
  rcases hn.lt_or_gt with h|h
  · have h1 : median < branch 1 x := by
      rw [← one_div_lt_one_div (branch_open hx 1).1 mark.1,mark.2.2]
      norm_num [branch,gaussInv]
      linarith
    rw [if_pos h.le,if_pos h.le,flip_no (branch_open hx 1) h1,formula hi]
    have hl : x < 1/2 := h.trans ((sub_lt_iff_lt_add).mpr
      ((sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)))
    norm_num [branch,gaussInv]
    constructor <;> field_simp <;> nlinarith [pow_pos hp 3, mul_le_mul_of_nonneg_right hl.le
      (sq_nonneg x),mul_le_mul_of_nonneg_right hl.le hp.le]
  rw [if_neg h.not_ge,if_neg h.not_ge,add_zero,add_zero]
  have hl : 2/5 < x := lt_trans (show 2/5 < median from lt_sub_iff_add_lt.mpr
    ((lt_sqrt (by norm_num)).mpr (by norm_num))) h
  simp only [branch,gaussInv,Nat.cast_zero,zero_add]
  constructor <;> field_simp <;> linarith [hx.2]

end
end Tidal.Subsequence
