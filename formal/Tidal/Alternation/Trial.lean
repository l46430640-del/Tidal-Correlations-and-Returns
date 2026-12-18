import Tidal.Alternation.Optimal

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation Subsequence
open Deviation (mbit bit median)
open Fresh (spell)
open scoped Classical

/-- A positive test whose image through a full pair of alternating
bits is a rational function: the unbounded digit sum disappears. -/
def trial (s x : ℝ) := (1+x)/((1+s*x)*(1+(s+1)*x))

def action (s x : ℝ) := (1+x)*(1/((1+x)*(1+(2+s)*(1+x))) +
  1/((2+x)*(1+(2+s)*(2+x))))

variable {s x : ℝ}

theorem trial_test (hs : 0 ≤ s) : Test (trial s) := by
  unfold trial
  refine ⟨by fun_prop,fun x hx => ?_⟩
  have hp := hx.1
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  calc
    1+x = 1*(1+1*x) := by ring
    _ ≤ _ := by gcongr <;> nlinarith

theorem fraction (hs : 0 ≤ s) (hx : x ∈ J) :
    push true (trial s) x = (1+x)/(firstYes x+1+x+s) := by
  let k := firstYes x
  let F := fun i : ℕ => (1+x)/((i+k:ℕ)+1+x+s)
  have hi := Ioo_subset_Icc_self hx
  have hp := hx.1
  have ht : Tendsto (fun i : ℕ => ((i+k:ℕ):ℝ)+1+x+s) atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro i
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hv : Tendsto F atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have h (j : ℕ) : weight (j+k) x * trial s (branch (j+k) x) = F j - F (j+1) := by
    rw [formula hi]
    unfold F trial branch gaussInv
    push_cast
    field_simp
    ring
  have ha : HasSum (fun j => weight (j+k) x * trial s (branch (j+k) x))
      ((1+x)/(k+1+x+s)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i =>
      mul_nonneg (positive hi _).le ((trial_test hs).unit (branch_mem hi _)).1)]
    simp_rw [h,Finset.sum_range_sub']
    simpa [F] using tendsto_const_nhds (x := F 0) |>.sub hv
  let g := fun i => weight i x * (flag true (branch i x) * trial s (branch i x))
  have h0 : ∑ j ∈ Finset.range k, g j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hn : ¬ firstYes x ≤ j := (Finset.mem_range.mp hj).not_ge
    simp [g,flag,yes_branch hx,hn]
  have h1 : HasSum (fun i => g (i+k)) ((1+x)/(k+1+x+s)) := by
    simpa only [g,flag,yes_branch hx,k,Nat.le_add_left,if_true,one_mul] using ha
  apply ((marked (trial_test hs) true).sum hi).unique
  simpa only [h0,zero_add] using h1.sum_range_add

theorem image (hs : 0 ≤ s) (hx : x ∈ J) (hb : bit x = true) :
    push false (push true (trial s)) x = action s x := by
  have he : x < median := of_decide_eq_true hb
  have h0 : median < branch 0 x := (beyond hx _).mpr (by norm_num; linarith [hx.2,mark.1])
  have h1 : median < branch 1 x := (beyond hx _).mpr (by norm_num; linarith)
  rw [zeros hx,if_pos he.le,fraction hs (branch_open hx 0),fraction hs (branch_open hx 1),
    firstYes,firstYes,if_neg h0.not_ge,if_neg h1.not_ge,
    formula (Ioo_subset_Icc_self hx),formula (Ioo_subset_Icc_self hx)]
  have hp := hx.1
  norm_num [action,branch,gaussInv]
  field_simp
  ring

end
end Tidal.Alternation
