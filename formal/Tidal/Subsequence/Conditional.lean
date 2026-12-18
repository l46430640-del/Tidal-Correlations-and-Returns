import Tidal.Fluctuation.Cut
import Tidal.Mixing.Dual

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Mixing Fluctuation
open Deviation (Pair bit mbit invariant median)
open scoped ENNReal Classical

/-! Condition on the entire future of one phase. Both bits retain
conditional probability at least one third. -/

def flag (b : Bool) (x : ℝ) : ℝ := if bit x = b then 1 else 0

theorem flag_test (b : Bool) : Test (flag b) := by
  refine ⟨Measurable.ite (measurableSet_eq_fun mbit measurable_const) measurable_const
    measurable_const,fun x _ => ?_⟩
  unfold flag
  split <;> simp [I]

def chance (b : Bool) (x : ℝ) : ℝ := if x ∈ J then P (flag b) x else 1/2

theorem m_chance (b : Bool) : Measurable (chance b) :=
  Measurable.ite measurableSet_Ioo (flag_test b).image.meas measurable_const

theorem chance_sum (x : ℝ) : chance true x + chance false x = 1 := by
  unfold chance
  by_cases h : x ∈ J
  · rw [if_pos h,if_pos h]
    have hi : x ∈ I := Ioo_subset_Icc_self h
    apply (((flag_test true).sum hi).add ((flag_test false).sum hi)).unique
    convert total hi using 1
    ext j
    cases hb : bit (branch j x) <;> simp [flag,hb]
  rw [if_neg h,if_neg h]
  norm_num

variable {x : ℝ}

theorem false_branch (hx : x ∈ J) (j : ℕ) :
    bit (branch j x) = false ↔ j = 0 ∨ j = 1 ∧ x ≤ median := by
  simp only [bit,decide_eq_false_iff_not,position hx,not_lt]
  rcases j with _|_|j
  · simp [show 1+x ≤ 2+median by linarith [hx.2,mark.1]]
  · norm_num
  have hh : (0:ℝ) ≤ j := by positivity
  simp [show ¬((j:ℝ)+1+1+1+x ≤ 2+median) by linarith [hx.1,mark.2.1]]

theorem first_two (hx : x ∈ J) (F : ℝ → ℝ) :
    HasSum (fun j => weight j x * (flag false (branch j x) * F (branch j x)))
      (weight 0 x * F (branch 0 x) +
        if x ≤ median then weight 1 x * F (branch 1 x) else 0) := by
  convert (hasSum_ite_eq 0 (weight 0 x * F (branch 0 x))).add
    (hasSum_ite_eq 1 (if x ≤ median then weight 1 x * F (branch 1 x) else 0)) using 1
  ext j
  rcases j with _|_|j <;> simp [flag,false_branch hx,ite_mul,mul_ite]

theorem head_chance (hx : x ∈ J) :
    chance false x = weight 0 x + if x ≤ median then weight 1 x else 0 := by
  rw [chance,if_pos hx]
  have h := first_two hx (fun _ => 1)
  simp only [mul_one] at h
  exact ((flag_test false).sum (Ioo_subset_Icc_self hx)).unique h

theorem chance_bounds (b : Bool) (x : ℝ) : chance b x ∈ Icc (1/3:ℝ) (2/3) := by
  by_cases h : x ∈ J
  case neg => norm_num [chance,h]
  have hi : x ∈ I := Ioo_subset_Icc_self h
  have h₀ : 1/3 ≤ weight 0 x := by
    rw [zero hi,one_div_le_one_div (by norm_num) (by linarith [h.1])]
    linarith [h.2]
  have h₁ : weight 0 x + weight 1 x ≤ 2/3 := by
    have := h.1
    rw [weight,weight,sub_add_sub_cancel]
    norm_num [tail]
    field_simp
    linarith
  have he := head_chance h
  have hs := chance_sum x
  split at he <;> cases b <;> constructor <;> linarith [positive hi 1]

theorem chance_mem (b : Bool) (x : ℝ) : chance b x ∈ I := by
  obtain ⟨hl,hu⟩ := chance_bounds b x
  constructor <;> linarith

theorem toss (b : Bool) {f : ℝ → ℝ} (hm : Measurable f) (hu : ∀ x, f x ∈ I) :
    (∫ x, flag b x * f (gaussMap x) ∂γ) = ∫ x, chance b x * f x ∂γ := by
  have ht : Test (fun x => flag b x * f (gaussMap x)) := by
    refine ⟨(flag_test b).meas.mul (hm.comp measurable_gaussMap),fun x _ => ?_⟩
    unfold flag
    split
    · simpa using hu (gaussMap x)
    simp [I]
  refine (stationary ht 1).symm.trans (integral_congr_ae ?_)
  filter_upwards [ae_gaussMeasure_mem_unit] with x hx
  rw [chance,if_pos hx]
  have hi : x ∈ I := Ioo_subset_Icc_self hx
  apply (ht.sum hi).unique
  simpa only [branch_gauss hx,mul_assoc] using (((flag_test b).sum hi).mul_right (f x))

end
end Tidal.Subsequence
