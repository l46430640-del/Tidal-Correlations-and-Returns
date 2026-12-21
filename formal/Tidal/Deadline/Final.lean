import Tidal.Deadline.Reader
import Tidal.Alert.Report

open Set Filter Topology Real MeasureTheory
namespace Tidal.Deadline
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Budget (joint)
open Echo (splitAt)
open Alert (Rounded)
open Spelling (between)

variable {A C d B η x y ε M r s : ℝ} {a w k L : ℕ}

theorem Clear.bit_first (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (ha : a+w = joint x y) (hg : gap x y ≤ splitAt x y)
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s) :
    Alert.accepts M r s := by
  have he := h.start (n := joint x y) le_rfl
  rw [← ha,Nat.add_sub_cancel] at he
  have hi := (Nat.le_add_right a w).trans_eq ha
  have hd := hi.trans (min_le_right ..)
  obtain ⟨_,v⟩ := h.window a he hd
  refine Budget.certifies ?_ v h.precision hi hr hs
  intro z hz t ht
  have hb := h.price a he
  have hu := (twos hz hb h.points.1 h.points.2 h.agree v.bits.1 ha).trans (Budget.bill_le ..)
  have hv : gap x y-a = w := by rw [Budget.joint,min_eq_left hg] at ha; omega
  refine (h.read a he hd _ hz _ (hu.trans ?_) t ht).1
  rw [hv,mul_comm (rate a)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right ..)) hb.le).trans
    (le_add_of_nonneg_right (extraFee_pos L))

/-- The length starting at the final bit is immaterial. All previous
digits are protected: those past the last paid one come from zeros. -/
theorem Clear.terminal_with {g : ℕ} (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (heq : g ≤ gap x y) (ha : a+w = splitAt x y) (hn : splitAt x y < g)
    (hl : g ≤ splitAt x y+L) (hk : Allowed x y g k (bonus a))
    {z : ℝ} (hz : z ∈ ({x,y} : Set ℝ)) (hr : Rounded A C d B η z M a r) :
    Alert.terminal r (4*exp (-M)) (g-a) := by
  have hh := h.start (n := splitAt x y) (min_le_right ..)
  rw [← ha,Nat.add_sub_cancel] at hh
  have hi := (Nat.le_add_right a w).trans_eq ha
  obtain ⟨_,v⟩ := h.window _ hh hi
  have hp := v.rounded h.precision hz hr
  exact Alert.terminal.of_bound hp fun _ ht =>
    h.through_with heq ha hn hl hk hz (by linarith only [ht])

theorem Clear.terminal {g : ℕ} (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (heq : g ≤ gap x y) (ha : a+w = splitAt x y) (hn : splitAt x y < g)
    (hl : g ≤ splitAt x y+L) (hk : Spelling.dueOnes x y g < k+1)
    {z : ℝ} (hz : z ∈ ({x,y} : Set ℝ)) (hr : Rounded A C d B η z M a r) :
    Alert.terminal r (4*exp (-M)) (g-a) := by
  exact h.terminal_with heq ha hn hl (allowed_of_due (bonus_nonneg a) hk) hz hr

theorem Clear.length_first_with (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (ha : a+w = splitAt x y) (hn : splitAt x y < gap x y)
    (hl : gap x y ≤ splitAt x y+L) (hk : Allowed x y (gap x y) k (bonus a))
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s) :
    Alert.confirmed M r s := by
  have hh := h.start (n := splitAt x y) (min_le_right ..)
  rw [← ha,Nat.add_sub_cancel] at hh
  have hi := (Nat.le_add_right a w).trans_eq ha
  obtain ⟨_,v⟩ := h.window _ hh hi
  have hp := v.rounded h.precision (by simp) hr
  have hq := v.rounded h.precision (by simp) hs
  have ht := h.terminal_with le_rfl ha hn hl hk (by simp) hr
  have hu := h.terminal_with le_rfl ha hn hl hk (by simp) hs
  have hw : w < gap x y-a := by omega
  exact ⟨_,w,Alert.resolved.prove ht hu hp hq (v.bits.shift (hi.trans hn.le)),
    (Alert.found_iff v.digits hi hp hq).mpr ⟨ht.before hw,hu.before hw,ha⟩⟩

theorem Clear.length_first (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (ha : a+w = splitAt x y) (hn : splitAt x y < gap x y)
    (hl : gap x y ≤ splitAt x y+L) (hk : between x y < k+1)
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s) :
    Alert.confirmed M r s := by
  exact h.length_first_with ha hn hl (allowed_of_due (bonus_nonneg a) hk) hr hs

theorem Clear.report_with (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (ha : a+w = joint x y) (hl : gap x y ≤ splitAt x y+L) (hk : Allowed x y (gap x y) k (bonus a))
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s) :
    Alert.report a M r s = some (gap x y,splitAt x y) := by
  have hh := h.start (n := joint x y) le_rfl
  rw [← ha,Nat.add_sub_cancel] at hh
  have hi := (Nat.le_add_right a w).trans_eq ha
  obtain ⟨_,v⟩ := h.window _ hh (hi.trans (min_le_right ..))
  refine Alert.answer ?_ (v.rounded h.precision (by simp) hr)
    (v.rounded h.precision (by simp) hs) (Alert.matching v.bits v.digits hi)
  rcases le_or_gt (gap x y) (splitAt x y) with hg|hn
  · exact (h.bit_first ha hg hr hs).confirmed
  exact h.length_first_with (ha.trans (min_eq_right hn.le)) hn hl hk hr hs

theorem Clear.report (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (ha : a+w = joint x y) (hl : gap x y ≤ splitAt x y+L) (hk : between x y < k+1)
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s) :
    Alert.report a M r s = some (gap x y,splitAt x y) := by
  exact h.report_with ha hl (allowed_of_due (bonus_nonneg a) hk) hr hs

end
end Tidal.Deadline
