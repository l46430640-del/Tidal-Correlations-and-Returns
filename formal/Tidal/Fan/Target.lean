import Tidal.Streak.Cross
import Tidal.Streak.Band

open Set Filter Topology Real
namespace Tidal.Fan
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near Sign side)

variable {x y t u z σ : ℝ} {n : ℕ}

/-- A whole interval of length proportional to the parent cylinder
keeps the tail in the prescribed neighborhood. -/
theorem branch_near {ρ : ℝ} (hr : 0 < ρ) (ht : t ∈ Icc ρ (1-ρ)) (hy : Point y)
    (he : |y-branch x n t| < ρ/2*len x n) :
    Agree n x y ∧ |gaussMap^[n] y-t| < ρ := by
  let a := t-ρ
  let b := t+ρ
  have ha : 0 ≤ a := by unfold a; linarith [ht.1]
  have hb : b ≤ 1 := by unfold b; linarith [ht.2]
  have hL := secant x n ha (show t ≤ 1 by linarith [ht.2]) (show a < t by unfold a; linarith)
  have hR := secant x n (show 0 ≤ t by linarith [ht.1]) hb (show t < b by unfold b; linarith)
  have hab : a ≤ b := by unfold a b; linarith
  rw [show t-a = ρ by unfold a; ring] at hL
  rw [show b-t = ρ by unfold b; ring] at hR
  have he' : y ∈ branch x n '' Ioo a b := by
    rw [abs_lt] at he
    rcases neg_one_pow_eq_or ℝ n with h|h <;> rw [h] at hL hR
    · exact intermediate_value_Ioo hab (continuous_branch x n ha) ⟨by linarith,by linarith⟩
    exact intermediate_value_Ioo' hab (continuous_branch x n ha) ⟨by linarith,by linarith⟩
  obtain ⟨v,hv,rfl⟩ := he'
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_lt hv.1,hv.2.trans_le hb⟩
  have h := cancel_word (word x n).val (word x n).property.2 hv'
  rw [(word x n).property.1] at h
  change gaussMap^[n] (branch x n v) = v at h
  refine ⟨same_word.mpr (hy.eq_word ⟨v,hv',rfl⟩).symm,?_⟩
  rw [h,abs_lt]
  obtain ⟨h₀,h₁⟩ := hv
  unfold a at h₀
  unfold b at h₁
  constructor <;> linarith

theorem branch_ball (ht : t ∈ Icc (1/10:ℝ) (9/10)) (hy : Point y)
    (he : |y-branch x n t| < len x n/200) :
    Agree n x y ∧ |gaussMap^[n] y-t| < 1/100 :=
  branch_near (by norm_num) ⟨by linarith [ht.1],by linarith [ht.2]⟩ hy (by linarith)

theorem to_target (hx : Point x) (hs : Sign σ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hd : 0 < side σ n * (t-gaussMap^[n] x)) :
    σ*(branch x n t-x) ∈ Icc 0 (len x n) := by
  have hm : branch x n t ∈ cyl x n := ⟨t,ht,rfl⟩
  have hh : IsPreconnected (cyl x n) :=
    isPreconnected_Ioo.image (branch x n)
      ((continuous_branch _ _ le_rfl).mono Ioo_subset_Icc_self)
  have hv := measure_mono (μ := volume) (hh.ordConnected.uIcc_subset (hx.mem n) hm)
  rw [volume_interval,length,ENNReal.ofReal_le_ofReal_iff (len_pos _ _).le,abs_le] at hv
  refine ⟨?_,by rcases hs with rfl|rfl <;> linarith⟩
  have hu := hx.iter n
  have he : branch x n (gaussMap^[n] x) = x := hx.prefix n
  have h₁ := len_pos x n
  rcases lt_trichotomy (gaussMap^[n] x) t with h|h|h
  · have h₂ := (mul_pos (half_pos h₁) (sub_pos.mpr h)).trans_le
      (secant x n hu.1.1.le ht.2.le h)
    rw [he] at h₂
    unfold side at hd
    rcases hs with rfl|rfl <;> rcases neg_one_pow_eq_or ℝ n with e|e <;>
      rw [e] at hd h₂ <;> linarith
  · rw [h] at he
    rw [he,sub_self,mul_zero]
  have h₂ := (mul_pos (half_pos h₁) (sub_pos.mpr h)).trans_le
    (secant x n ht.1.le hu.1.2.le h)
  rw [he] at h₂
  unfold side at hd
  rcases hs with rfl|rfl <;> rcases neg_one_pow_eq_or ℝ n with e|e <;>
    rw [e] at hd h₂ <;> linarith

def next (u : ℝ) := if u < median then (3:ℝ)/5 else 3/10

theorem next_mem (u : ℝ) : next u ∈ Icc (1/10:ℝ) (9/10) := by
  unfold next
  split <;> norm_num

theorem ahead (hs : Sign σ) (he : 0 < σ*(y-u)) (hb : bit u ≠ bit y) :
    0 < σ*(next u-u) := by
  obtain ⟨h₁,h₂⟩ := Streak.center
  by_cases h : u < median
  · have hh : median ≤ y := le_of_not_gt fun hv => hb (by simp [bit,h,hv])
    rw [next,if_pos h]
    rcases hs with rfl|rfl <;> linarith
  have hh : y < median := by
    by_contra hn
    exact hb (by simp [bit,h,hn])
  rw [next,if_neg h]
  rcases hs with rfl|rfl <;> linarith

theorem flip (hh : |y-next u| < 1/100) :
    bit u ≠ bit y ∧ ⌊1/y⌋₊ = if u < median then 1 else 3 := by
  obtain ⟨h₁,h₂⟩ := Streak.center
  unfold next at hh
  split_ifs at * with h
  · have ht : 1/2 < y ∧ y < 1 := by rw [abs_lt] at hh; constructor <;> linarith
    have hp : 0 < y := by linarith [ht.1]
    refine ⟨by simp [bit,h,show ¬y < median by linarith [ht.1]],?_⟩
    rw [Nat.floor_eq_iff (by positivity),Nat.cast_one,le_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith [ht.1,ht.2]
  have ht : 1/4 < y ∧ y < 1/3 := by rw [abs_lt] at hh; constructor <;> linarith
  have hp : 0 < y := by linarith [ht.1]
  refine ⟨by simp [bit,h,show y < median by linarith [ht.2]],?_⟩
  rw [Nat.floor_eq_iff (by positivity),Nat.cast_ofNat,le_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith [ht.1,ht.2]

end
end Tidal.Fan
