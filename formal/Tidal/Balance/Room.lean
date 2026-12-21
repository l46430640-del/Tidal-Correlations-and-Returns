import Tidal.Balance.Partial
import Tidal.Balance.Bundle

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Spelling (threshold room)

variable {E r x : ℝ} {S H L : Set ℝ} {u b : Bool}

private theorem pair_front (hs : S ⊆ arc 1 H ∪ arc 2 L) (hh : Shape H) (hl : Shape L)
    (eh : load (row 1) H ≤ 0.66*E) (el : load (row 2) L ≤ 0.194*E)
    (hE : 0 < E) (hn : S.Nonempty) (h : ∀ t ∈ S, 1+median-t < r) :
    1.0012*phase.real S ≤ r*E := by
  by_cases ht : ∃ t ∈ S, t ≤ 1/2
  · obtain ⟨t,ht,ht'⟩ := ht
    have hr : 0.914 ≤ r := by linarith [h t ht,threshold.1.1]
    linarith only [covered hh hl hs,eh,el,hE,mul_le_mul_of_nonneg_right hr hE.le]
  push Not at ht
  have hu : S ⊆ arc 1 H := fun t ha =>
    (hs ha).resolve_right fun hz => (ht t ha).not_ge (hl.low hz).2
  obtain ⟨t,ha⟩ := hn
  have hr : 0 < r-0.4142 := by
    linarith [h t ha,threshold.1.1,(arc_open (by norm_num : (1:ℝ) ≤ 1) (hu ha)).2]
  have hv : S ⊆ arc 1 (H ∩ slice 1 (r-0.4142)) := by
    intro x hx
    obtain ⟨y,⟨hy,hj⟩,he⟩ := hu hx
    refine ⟨y,⟨⟨hy,?_⟩,hj⟩,he⟩
    change coord 1 y < _
    rw [coord_one hj.1]
    unfold gaussInv at he
    linarith [h _ hx,threshold.1.1]
  have hw := measureReal_mono (μ := phase) hv
  rw [arc_size le_rfl (hh.meas.inter (slice_meas ..))] at hw
  have hb := upper_side.bound hh hr
  rw [ray_one,add_sub_cancel] at hb
  linarith only [hw,hb,mul_le_mul_of_nonneg_left eh
    (by linarith : 0 ≤ r)]

private theorem pair_back (hs : S ⊆ arc 1 H ∪ arc 2 L) (hh : Shape H) (hl : Shape L)
    (eh : load (row 1) H ≤ 0.66*E) (el : load (row 2) L ≤ 0.194*E)
    (hE : 0 < E) (hn : S.Nonempty) (h : ∀ t ∈ S, t < r) :
    1.0012*phase.real S ≤ r*E := by
  by_cases hr : r ≤ 0.707
  · have hv : S ⊆ arc 2 L := fun t ht =>
      (hs ht).resolve_left fun ha => (h _ ht).not_ge (hr.trans (hh.high ha))
    obtain ⟨t,ht⟩ := hn
    have hu : 0.4142 ≤ r := by linarith [threshold.1.1,(hl.low (hv ht)).1,h _ ht]
    have hw := measureReal_mono (μ := phase) hv
    rw [arc_size (by norm_num) hl.meas] at hw
    linarith only [hw,el,hE,mul_le_mul_of_nonneg_right hu hE.le]
  by_cases hu : 1 ≤ r
  · linarith only [covered hh hl hs,eh,el,hE,mul_le_mul_of_nonneg_right hu hE.le]
  have hv : S ⊆ arc 1 (H ∩ (slice 1 (1-r))ᶜ) ∪ arc 2 L := by
    intro x hx
    refine (hs hx).imp_left ?_
    rintro ⟨y,⟨hy,hj⟩,he⟩
    refine ⟨y,⟨⟨hy,?_⟩,hj⟩,he⟩
    change ¬ coord 1 y < _
    rw [coord_one hj.1]
    unfold gaussInv at he
    linarith [h _ hx]
  have hw := (measureReal_mono (μ := phase) hv).trans (measureReal_union_le (μ := phase) _ _)
  rw [arc_size le_rfl (hh.meas.inter (slice_meas ..).compl),arc_size (by norm_num) hl.meas] at hw
  have hb := hh.high_room (r := 1-r) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hb
  linarith only [hw,hb,el,mul_le_mul_of_nonneg_left eh (by linarith : 0 ≤ r),
    mul_le_mul_of_nonneg_right (le_of_not_ge hr) hE.le,hE]

theorem Bundle.room_bound (hb : Bundle E b S) (hE : 0 < E)
    (hj : S ⊆ J) (hn : S.Nonempty) (h : ∀ t ∈ S, room u b t < r) :
    1.0012*phase.real S ≤ r*E := by
  cases hb with
  | one hs hr he =>
    cases u
    · simp only [room,Bool.false_eq_true,if_false,if_true] at h
      obtain ⟨x,hx⟩ := hn
      have ht : 0 < r-0.5857 := by linarith [(hj hx).1,h x hx,threshold.1.2]
      have hi := lower_side.bound hr ht
      rw [ray_zero,slice_zero,load_flat,add_sub_cancel] at hi
      have hv := measureReal_mono (μ := phase) (subset_inter hs
        (show S ⊆ Iio (r-0.5857) from fun t h' => show t < _ by linarith [h t h',threshold.1.2]))
      linarith only [hi,hv,mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ r)]
    exact hr.paid he hE hs hj hn h
  | two hs hh hl eh el =>
    cases u
    · exact pair_back hs hh hl eh el hE hn h
    exact pair_front hs hh hl eh el hE hn h
  | more hs _ ha ew =>
    obtain ⟨t,ht⟩ := hn
    have hr : 0.5 ≤ r := by
      have hh := ha (hs ht)
      specialize h _ ht
      cases u <;> simp only [room,Bool.false_eq_true,if_false,if_true] at h <;>
        linarith [hh.1,hh.2,threshold.1.1]
    linarith only [measureReal_mono (μ := phase) hs,ew,hE,mul_le_mul_of_nonneg_right hr hE.le]

theorem Bundle.allow (hb : Bundle E b S) (hE : 0 < E) (hj : S ⊆ J) (hn : S.Nonempty)
    (hbit : ∀ t ∈ S, bit t = b) (u : Bool) :
    ∃ t ∈ S, 1.001*phase.real S ≤ room u b t*E := by
  by_contra! h
  let r := 1.001*phase.real S/E
  have he : r*E = 1.001*phase.real S := div_mul_cancel₀ _ hE.ne'
  have hv := hb.room_bound hE hj hn (u := u) (r := r)
    (fun t ht => (lt_div_iff₀ hE).mpr (h t ht))
  obtain ⟨t,ht⟩ := hn
  have hp : 0 < room u b t := lt_of_lt_of_le (by norm_num) (Spelling.room_range u (hj ht) (hbit t ht)).1
  linarith only [h _ ht,hv,he,mul_pos hp hE]

end
end Tidal.Balance
