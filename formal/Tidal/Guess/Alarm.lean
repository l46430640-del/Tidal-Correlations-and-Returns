import Tidal.Guess.Decision
import Tidal.Guess.Density

open Set Filter Topology Real MeasureTheory
namespace Tidal.Guess
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Spelling
open Subsequence (letter)
open Echo (splitAt)
open Budget (joint)
open Deadline (Clear extraFee)
open Alert (Rounded)

variable {A C d B η x y ε M : ℝ} {w k L J : ℕ} {price : ℕ → ℝ}

/-- The alarm still cannot ring before the deadline. At the deadline
a certificate through the preceding bit now suffices. -/
theorem rings (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (hl : gap x y ≤ splitAt x y+L) (hk : short x y < k+1)
    (hj : Bell.Reliable A C d B η J) (hi : J ≤ joint x y-w)
    (hz : M ≤ Bell.scale (joint x y-w) (price (joint x y-w))) :
    Bell.Rings A C d B η x y w (rule w J price) price := by
  refine ⟨h.space,?_⟩
  intro a ha r s hr hs
  have hstart := h.start (n := joint x y) le_rfl
  obtain ⟨_,v⟩ := h.window (joint x y-w) hstart
    ((Nat.sub_le ..).trans (min_le_right ..))
  split
  case isFalse he => exact quiet hj v.bits v.digits (lt_of_le_of_ne ha he) hr hs
  rename_i he
  rw [← he,Nat.add_sub_cancel] at hi hz
  have hb := v.bits
  have hd := v.digits
  have hu := hz
  have hm : M ≤ price a := hu.trans (min_le_left ..)
  rw [rule,if_pos hi]
  have hp := hj a hi x _ _ hr
  have hq := hj a hi y _ _ hs
  have h₁ : Rounded A C d B η x M a r := by
    obtain ⟨p,hp,ht⟩ := hr
    exact ⟨p,hp,ht.trans (exp_le_exp.mpr (neg_le_neg hm))⟩
  have h₂ : Rounded A C d B η y M a s := by
    obtain ⟨q,hq,ht⟩ := hs
    exact ⟨q,hq,ht.trans (exp_le_exp.mpr (neg_le_neg hm))⟩
  by_cases hc : between x y < k+1
  · exact certain_dates he (Bell.sharpen (h.report he hl hc h₁ h₂) hu)
  have hn : splitAt x y < gap x y-1 := by
    by_contra! ht
    unfold between dueOnes at hc
    rw [Nat.sub_eq_zero_of_le (show gap x y ≤ splitAt x y+1 by omega)] at hc
    simp [tally] at hc
  have he' : a+w = splitAt x y := he.trans (min_eq_right (by omega))
  have hv {t : ℝ} {i : ℕ} (ht : Alert.terminal t (4*exp (-M)) i) :
      Alert.terminal t (4*exp (-Bell.scale a (price a))) i :=
    (Alert.terminal_iff (by positivity)).mpr fun z he =>
      (Alert.terminal_iff (by positivity)).mp ht z (he.trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hu)) (by norm_num)))
  exact next_date he' hn hb hd hp hq
    (hv (h.terminal (Nat.sub_le ..) he' hn (by omega) hk (by simp) h₁))
    (hv (h.terminal (Nat.sub_le ..) he' hn (by omega) hk (by simp) h₂))

end
end Tidal.Guess
