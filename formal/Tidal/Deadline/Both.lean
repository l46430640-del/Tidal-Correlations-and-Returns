import Tidal.Deadline.Test
import Tidal.Spelling.Between

open Set Filter Topology Real MeasureTheory
namespace Tidal.Deadline
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Echo (splitAt)
open Budget (pay_until common_bill count_bill certifies)
open Alert (Rounded accepts)

variable {A C d B η x y ε M z r s : ℝ} {a w k L : ℕ}

theorem twos (hz : z ∈ ({x,y} : Set ℝ)) (hp : 0 < B)
    (hx : Point x) (hy : Point y) (he : Agree (splitAt x y) x y)
    (hd : differs x y (gap x y)) (ha : a+w = Budget.joint x y) :
    spend B (gaussMap^[a] z) (max (gap x y) (splitAt x y)-a) ≤
      Budget.bill B (fun i => Subsequence.letter x (a+i)) (gap x y-a) := by
  have h₁ : a ≤ min (gap x y) (splitAt x y) := (Nat.le_add_right ..).trans_eq ha
  have ht (i : ℕ) (hi : i ∈ Ico (gap x y-a) (max (gap x y) (splitAt x y)-a)) :
      digit (gaussMap^[a] z) i = 2 := by
    have hg := le_min_iff.mp h₁
    obtain ⟨hu,hv⟩ := hi
    rw [show digit (gaussMap^[a] z) i = digit z (a+i) by
      rw [digit,digit,add_comm a,Function.iterate_add_apply]]
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact Streak.twin hx hy he hd _ (by omega) (by omega)
    exact Streak.twin hy hx he.symm (Ne.symm hd) _ (by omega) (by omega)
  have hz' : Point z := by
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact hx
    exact hy
  have ht' := pay_until hp (hz'.iter a) (Nat.sub_le_sub_right (le_max_left ..) a) ht
  rw [common_bill z hz] at ht'
  exact ht'

private theorem pay (hz : z ∈ ({x,y} : Set ℝ)) (hp : 0 < B)
    (hx : Point x) (hy : Point y) (he : Agree (splitAt x y) x y)
    (hd : differs x y (gap x y)) (ha : a+w = Budget.joint x y)
    (hl : gap x y ≤ splitAt x y + L) (hk : Spelling.ongoing x y (splitAt x y) < k+1) :
    spend B (gaussMap^[a] z) (max (gap x y) (splitAt x y)-a) ≤
      (↑(w+k):ℝ)*B + log 96*L := by
  have h₁ : a ≤ min (gap x y) (splitAt x y) := (Nat.le_add_right ..).trans_eq ha
  have ht' := twos hz hp hx hy he hd ha
  have he' : Spelling.ongoing x y (splitAt x y+0) < k+1 := hk
  refine ht'.trans ((count_bill (j := 0) hp h₁ ha.ge hl he').trans_eq ?_)
  push_cast
  ring

/-- Pay for w digits before the first date and the matched ones
starting at the length split. Twos beyond a bit split are free. -/
theorem Clear.both (h : Clear A C d B η x y ε M (log 96*L) w (w+k))
    (ha : a+w = Budget.joint x y) (hl : gap x y ≤ splitAt x y + L) (hk : Spelling.ongoing x y (splitAt x y) < k+1)
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s) :
    accepts M r s := by
  have he := h.start (n := Budget.joint x y) le_rfl
  rw [← ha,Nat.add_sub_cancel] at he
  have hi := (Nat.le_add_right a w).trans_eq ha
  have hd := hi.trans (min_le_right ..)
  obtain ⟨_,v⟩ := h.window a he hd
  refine certifies ?_ v h.precision hi hr hs
  intro z hz t ht
  exact (h.read a he hd _ hz _ (pay hz (h.price a he) h.points.1 h.points.2 h.agree
    v.bits.1 ha hl hk) t ht).1

end
end Tidal.Deadline
