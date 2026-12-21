import Tidal.Balance.Split
import Tidal.Balance.Density

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

variable {S K : Set ℝ} {E h r P C : ℝ} {b : Bool}

/-- The minimum split digit on a shared one with the indicated next bit. -/
def startDigit (b : Bool) : ℕ := if b then 3 else 2

theorem Bundle.cap (hb : Bundle E b S) (he : 0 < E) (hh : startDigit b ≤ h)
    (hr : r ∈ Icc (0:ℝ) 1) :
    (h+r)*phase.real (Balance.cap h r S) ≤ E := by
  have hh' : (2:ℝ) ≤ startDigit b := by cases b <;> norm_num [startDigit]
  have hp : 0 ≤ h+r := by linarith [hr.1]
  cases hb with
  | one hs hw ew =>
    norm_num [startDigit] at hh
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (cap_mono h r hs)) hp).trans
      ((hw.density hh hr).trans ew)
  | two hs ha ha' ea ea' =>
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (cap_mono h r hs)) hp).trans
      (cap_pair (by linarith) hr he ha ha' ea ea')
  | more hs hw ha ew =>
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (cap_mono h r hs)) hp).trans
      (cap_small (by linarith) hr he hw ha ew)

/-- No loss of constant at the endpoint of an incomplete group of
inverse digits. C is the available length in the fractional coordinate. -/
theorem pooled (hb : Bundle E b S) (he : 0 < E) (hp : 0 ≤ P) (hc : 0 < C)
    (hk : ∀ y ∈ K, ∃ (d : ℕ) (t : ℝ), startDigit b ≤ d ∧ t ∈ S ∧ t ∈ J ∧
      1/C ≤ d+P+t ∧ y = 1/(d+P+t)) :
    volume K ≤ ENNReal.ofReal (E*C) := by
  let m := startDigit b
  let i := ⌊1/C-((m:ℝ)+P)⌋₊
  let h := ((m:ℝ)+i)+P
  let r := max (1/C-h) 0
  have hm : (2:ℝ) ≤ m := by cases b <;> norm_num [m,startDigit]
  have hi := Nat.lt_floor_add_one (1/C-((m:ℝ)+P))
  have hu : 1/C-h < 1 := by unfold h i; linarith
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨le_max_right ..,max_le hu.le zero_le_one⟩
  have hh : (m:ℝ) ≤ h := by unfold h; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hv : 1/C ≤ h+r := by
    have : 1/C-h ≤ r := le_max_left ..
    linarith
  have hs : K ⊆ cap h r S := by
    intro y hy
    obtain ⟨d,t,hd,ht,hj,hh',rfl⟩ := hk y hy
    have hd' : m+i ≤ d := by
      by_cases hg : 0 ≤ 1/C-((m:ℝ)+P)
      · have hi' : (i:ℝ) ≤ 1/C-((m:ℝ)+P) := Nat.floor_le hg
        by_contra! hn
        have : (d:ℝ)+1 ≤ (m:ℝ)+i := by exact_mod_cast hn
        linarith [hj.2]
      have he' : i = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [he',add_zero]
      exact hd
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hd'
    have hl : (d:ℝ)+P = h+k := by rw [hk]; unfold h; push_cast; ring
    rw [hl] at hh' ⊢
    apply cap_enter ht hj
    unfold r
    rw [add_max]
    exact max_le (by linarith) (by linarith [hj.1,Nat.cast_nonneg (α := ℝ) k])
  refine (measure_mono hs).trans ?_
  rw [volume_of (cap_open (by linarith : 1 ≤ h))]
  apply ENNReal.ofReal_le_ofReal
  have ht := (mul_le_mul_of_nonneg_right hv measureReal_nonneg).trans (hb.cap he hh hr)
  rwa [div_mul_eq_mul_div,one_mul,div_le_iff₀ hc] at ht

end
end Tidal.Balance
