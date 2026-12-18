import Tidal.Alternation.Margin
import Tidal.Alternation.Transfer

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation Subsequence
open Deviation (mbit bit median)
open Fresh (spell)
open scoped Classical

variable {t x : ℝ}

theorem factor (hx : x ∈ J) (j : ℕ) :
    weight j x * ((1+branch j x)/2) = (1+x)/2 * (branch j x)^2 := by
  have := hx.1
  rw [formula (Ioo_subset_Icc_self hx)]
  unfold branch gaussInv
  field_simp
  ring

private theorem term (ht : t ∈ I) (hx : x ∈ J) (hb : bit x = true) {j : ℕ} (hj : j ≤ 1) :
    weight j x * push true (kernel t) (branch j x) =
    (1+x)/2 * (squares (2+1/(j+1+x)+t)/(j+1+x)^2) := by
  have hr : median < branch j x := by
    rw [beyond hx]
    have hm : x < median := of_decide_eq_true hb
    have : (j:ℝ) ≤ 1 := by exact_mod_cast hj
    linarith
  rw [ones ht (branch_open hx _),← mul_assoc,factor hx,firstYes,if_neg hr.not_ge]
  norm_num [branch,gaussInv]
  ring

private theorem improves (ht : t ∈ I) (hx : x ∈ J) (hb : bit x = true) :
    let f := push true (kernel t)
    (1+x)/2 * (credit t * gain x) ≤ push false f x - f x := by
  have hm : x < median := of_decide_eq_true hb
  dsimp only
  rw [zeros hx,if_pos hm.le,term ht hx hb (by decide),term ht hx hb (by decide),
    ones ht hx,firstYes,if_pos hm.le,← mul_add,← mul_sub]
  norm_num
  simpa only [one_div] using mul_le_mul_of_nonneg_left (margin ht hx.1.le)
    (show 0 ≤ (1+x)/2 by linarith [hx.1])

def residue (y : ℝ) := 2*y-5*y^2

private theorem difference (hx : x ∈ J) (j : ℕ) :
    (branch j x)^2 * gain (branch j x) =
    residue (branch j x)-residue (branch (j+1) x) := by
  have := hx.1
  unfold branch gaussInv gain residue
  push_cast
  field_simp
  ring

private theorem shift {f : ℝ → ℝ} (hf : Test f) (hx : x ∈ J) :
    HasSum (fun j => weight (j+firstYes x) x * f (branch (j+firstYes x) x))
      (push true f x) := by
  let g := fun j => weight j x * (flag true (branch j x) * f (branch j x))
  have h0 : ∑ j ∈ Finset.range (firstYes x), g j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hn : ¬ firstYes x ≤ j := (Finset.mem_range.mp hj).not_ge
    simp [g,flag,yes_branch hx,hn]
  have h := (hasSum_nat_add_iff (f := g) (g := push true f x) (firstYes x)).mpr
    (by rw [h0,add_zero]; exact (marked hf true).sum (Ioo_subset_Icc_self hx))
  simpa only [g,flag,yes_branch hx,Nat.le_add_left,if_true,one_mul] using h

/-- A transfer bound for the branch union selected by bit one. -/
theorem telescope {f g R H : ℝ → ℝ} (hf : Test f) (hg : Test g) (hx : x ∈ J)
    (hc : Continuous R) (hz : R 0 = 0)
    (hi : ∀ y ∈ J, bit y = true → (1+y)/2 * H y ≤ g y - f y)
    (hd : ∀ j : ℕ, R (branch j x)-R (branch (j+1) x) ≤ (branch j x)^2 * H (branch j x)) :
    (1+x)/2 * R (branch (firstYes x) x) ≤ push true g x - push true f x := by
  let k := firstYes x
  let F := fun j => (1+x)/2 * R (branch (j+k) x)
  have ht' : Tendsto (fun i : ℕ => ((i+k:ℕ):ℝ)+1+x) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro i
    push_cast
    linarith [hx.1,Nat.cast_nonneg (α := ℝ) k]
  have hv : Tendsto (fun i => branch (i+k) x) atTop (𝓝 0) :=
    tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop ht'
  have hu : Tendsto F atTop (𝓝 0) := by
    simpa [F,Function.comp_def,hz] using
      (hc.continuousAt.tendsto.comp hv).const_mul ((1+x)/2)
  have hs := (shift hg hx).sub (shift hf hx)
  have hl : Tendsto (fun n => ∑ i ∈ Finset.range n, (F i - F (i+1))) atTop (𝓝 (F 0)) := by
    simp_rw [Finset.sum_range_sub']
    simpa using tendsto_const_nhds (x := F 0) |>.sub hu
  simp only [F,zero_add] at hl
  refine le_of_tendsto_of_tendsto hl hs.tendsto_sum_nat
    (Eventually.of_forall fun n => Finset.sum_le_sum fun i _ => ?_)
  have hb := (yes_branch hx (i+k)).mpr (Nat.le_add_left ..)
  have hh := mul_le_mul_of_nonneg_left (hi _ (branch_open hx _) hb)
    (positive (Ioo_subset_Icc_self hx) (i+k)).le
  rw [← mul_assoc,factor hx,mul_sub,mul_assoc] at hh
  rw [show i+1+k=i+k+1 by omega,← mul_sub]
  exact (mul_le_mul_of_nonneg_left (hd _) (by linarith [hx.1])).trans hh

theorem insert (ht : t ∈ I) (hx : x ∈ J) :
    let f := push true (kernel t)
    (1+x)/2 * credit t * residue (branch (firstYes x) x) ≤
      push true (push false f) x - push true f x := by
  rw [mul_assoc]
  have hf := pushed (test ht) true
  refine telescope (R := fun y => credit t * residue y) (H := fun y => credit t * gain y)
    hf (pushed hf false) hx (by unfold residue; fun_prop) (by simp [residue])
    (fun _ h => improves ht h) ?_
  intro j
  rw [← mul_sub,← difference hx]
  exact le_of_eq (by ring)

end
end Tidal.Alternation
