import Tidal.Guess.Single
import Tidal.Spelling.Between

open Set Filter Topology Real MeasureTheory
namespace Tidal.Guess
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Spelling
open Subsequence (letter)
open Echo (splitAt)

variable {x σ r V l : ℝ} {k : ℕ} {A : Set ℝ} {f : ℝ → ℝ}

def short (x y : ℝ) := dueOnes x y (gap x y-1)

private theorem left_half {p : ℕ} (hp : 1 ≤ p) (h : ∀ x ∈ A, 1/2 < x) :
    ∀ z ∈ completion p A, 1/2 < z := by
  intro z hz
  obtain ⟨y,hy,hb,hc⟩ := inside hz
  have hx := hb.typical.1
  have hs := Streak.matching hx hc.1 (same_word.mpr (hc.1.eq_word hc.2.1).symm) (show 0 < p from hp)
  have ha : 1/z = digit y 0 + gaussMap^[1] z := by rw [hs]; exact hc.1.reciprocal 0
  have ht : 1/y = digit y 0 + gaussMap^[1] y := hx.reciprocal 0
  have he := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1/2) (h y hy)
  have hd : digit y 0 < 2 := by
    exact_mod_cast (show (digit y 0:ℝ) < 2 by linarith only [he,ht,(hx.iter 1).1.1])
  have hd' : (digit y 0:ℝ) ≤ 1 := by exact_mod_cast (show digit y 0 ≤ 1 by omega)
  simpa only [one_div_one_div] using one_div_lt_one_div_of_lt (one_div_pos.mpr hc.1.1.1)
    (show 1/z < 2 by linarith only [ha,hd',(hc.1.iter 1).1.2])

theorem extra : Matched 1 (2/3) := by
  intro u k hk S hs
  have ht : S ⊆ target u k := fun _ h => (hs _ h).2.1
  have hp : S ⊆ Ioo (0:ℝ) 1 := fun _ h => (hs _ h).1.1
  have hr : (0:ℝ) ≤ 2/3 := by norm_num
  rcases S.eq_empty_or_nonempty with he|he
  · subst S
    exact reduced hr hk ht hp ht (by simp) (Covers.same _ _)
  obtain ⟨x,hx⟩ := he
  have hv := ht hx
  have hj : tally u (stop u k) = k := by
    unfold target at hv
    split at hv
    · assumption
    exact False.elim hv
  have hl := tally_le u (stop u k)
  obtain ⟨p,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show stop u k ≠ 0 by omega)
  have hu := completion_sub hn ht
  have hm := portion_sum hn ht (fun _ h => (hs _ h).2.2)
  by_cases he : 2 ≤ k
  · exact reduced hr hk ht hp hu hm (covers hn he ht)
  obtain rfl : k = 1 := by omega
  refine ⟨ht,?_,?_,fun h => one_room h hp ht hu hm ?_⟩
  · refine hm.trans ((mul_le_mul_right ((measure_mono hu).trans (length ..)) _).trans_eq ?_)
    rw [ENNReal.ofReal_mul hr]
  · intro h
    refine hm.trans ((mul_le_mul_right ((measure_mono hu).trans (leading_zero hk h).1) _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hr]
    congr 1
    ring
  intro h
  apply left_half _ h
  by_contra! he
  rw [hn,show p = 0 by omega] at hj
  have hf : u 0 = false := by
    cases hu : u 0
    · rfl
    exact False.elim (by linarith only [first_true hk hu hv,h x hx,threshold.1.2])
  rw [tally_next] at hj
  simp [tally,hf] at hj

theorem short_bound (h : Scale.Calibrated V σ A f) (he : Scale.error V ≤ 1/100000)
    (hl : l ∈ A) (hr : r ∈ Ioc (0:ℝ) (1/100000)) (hk : 0 < k) :
    volume (Ioo 0 r ∩ {ε | l+ε ∈ A ∧ k ≤ short (f l) (f (l+ε))}) ≤
      ENNReal.ofReal (4/5*peak k*r) := by
  rw [show (4:ℝ)/5 = 6/5*(2/3) by norm_num]
  exact charged extra (by norm_num) h he hl hr hk

end
end Tidal.Guess
