import Tidal.Balance.Shape
import Tidal.Balance.Light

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
open Fluctuation (mark)

/-- Possible loss sets at the digit split. The cases distinguish
a first one, a single leading zero and two or more leading zeros. -/
inductive Bundle (E : ℝ) : Bool → Set ℝ → Prop
  | one {S R} (h : S ⊆ R) (hr : Shape R) (he : load pool R ≤ E) : Bundle E true S
  | two {S H L} (h : S ⊆ arc 1 H ∪ arc 2 L) (hh : Shape H) (hl : Shape L)
      (eh : load (row 1) H ≤ 0.66*E) (el : load (row 2) L ≤ 0.194*E) : Bundle E false S
  | more {S W} (h : S ⊆ W) (hw : MeasurableSet W) (ha : W ⊆ Icc (0.5:ℝ) 0.708)
      (ew : phase.real W ≤ 0.43*E) : Bundle E false S

/-- A bounded split can afford one more unresolved one. -/
structure Short (j : ℕ) (b : Bool) (S : Set ℝ) : Prop where
  price : phase.real S ≤ 0.555*peak j
  upper : b = false → (∀ t ∈ S, 1/2 < t) → phase.real S ≤ 0.405*peak j

variable {E x r : ℝ} {S R H L : Set ℝ}

theorem Shape.meas (hr : Shape R) : MeasurableSet R := by
  obtain ⟨A,_,ha,_,rfl,_⟩ := hr
  exact measurable _ ha

theorem Shape.lt (hr : Shape R) (hx : x ∈ R) : x < median := by
  obtain ⟨A,_,_,_,rfl,_⟩ := hr
  exact of_decide_eq_true hx.1

theorem Shape.full (hr : Shape R) : 1.073*phase.real R ≤ load pool R := by
  obtain ⟨A,_,ha,_,rfl,_⟩ := hr
  exact Balance.full ha

theorem Shape.high (hr : Shape R) (hx : x ∈ arc 1 R) : 0.707 ≤ x := by
  obtain ⟨t,⟨ht,hj⟩,rfl⟩ := hx
  have := hj.1
  exact le_trans (by linarith [threshold.2] : 0.707 ≤ 1/(1+median))
    (one_div_le_one_div_of_le (by positivity) (by linarith [hr.lt ht]))

theorem Shape.low (hr : Shape R) (hx : x ∈ arc 2 R) : median ≤ x ∧ x ≤ 1/2 := by
  obtain ⟨t,⟨ht,hj⟩,rfl⟩ := hx
  have := hj.1
  have hh := one_div_le_one_div_of_le (by positivity : 0 < 2+t)
    (show 2+t ≤ 2+median by linarith [hr.lt ht])
  rw [← mark.2.2,one_div_one_div] at hh
  exact ⟨hh,one_div_le_one_div_of_le (by norm_num) (by linarith : 2 ≤ 2+t)⟩

theorem covered (hh : Shape H) (hl : Shape L) (hs : S ⊆ arc 1 H ∪ arc 2 L) :
    phase.real S ≤ load (row 1) H+load (row 2) L := by
  rw [← arc_size (by norm_num) hh.meas,← arc_size (by norm_num) hl.meas]
  exact (measureReal_mono hs).trans (measureReal_union_le _ _)

theorem Shape.high_room (hr : Shape R) (ht : 0 ≤ r) (ht' : r ≤ 0.3) :
    load (row 1) (R ∩ (slice 1 r)ᶜ) ≤ (1-r)*load (row 1) R := by
  obtain ⟨A,_,ha,_,rfl,_⟩ := hr
  have hp : (1:ℝ) ∈ I := by simp [I]
  have hf := ray_law hp
  have hg := hf.union (A := prepend true A ∩ slice 1 r)
    ((measurable true ha).inter (slice_meas 1 r).compl)
    (disjoint_left.mpr (fun _ h g => g.2 h.2))
  rw [← inter_union_distrib_left,union_compl_self,inter_univ] at hg
  rw [← ray_one]
  rcases ht.eq_or_lt with h|h
  · subst r
    simp only [sub_zero,one_mul]
    exact hf.mono inter_subset_left
  have he : load (ray 1) (prepend true A) ≤ 1/(1+r)*phase.real A := by
    rw [transfer hf ha]
    apply hf.lift.upper ha
    intro x hx _
    rw [lift_ray hp hx]
    exact (coarse (by linarith [(start_range hx).1] : 2 ≤ start x+1)).2.trans
      (one_div_le_one_div_of_le (by positivity) (by linarith [(start_range hx).1]))
  have hi := low_mass hp ha h (by linarith)
  rw [div_eq_mul_one_div r,mul_assoc] at hi
  linarith only [hg,mul_le_mul_of_nonneg_left he h.le,hi]

theorem Shape.paid (hr : Shape R) (he : load pool R ≤ E) (hE : 0 < E)
    (hs : S ⊆ R) (hj : S ⊆ J) (hn : S.Nonempty) (h : ∀ t ∈ S, 1-t < r) :
    1.0012*phase.real S ≤ r*E := by
  have hl := hr.full
  by_cases hh : 1 ≤ r
  · linarith only [measureReal_mono (μ := phase) hs,hl,he,measureReal_nonneg (μ := phase) (s := S),
      mul_le_mul_of_nonneg_right hh hE.le]
  obtain ⟨t,ht⟩ := hn
  have ht' : 1-r ≤ median := by linarith [h _ ht,hr.lt (hs ht)]
  have hp : 0 ≤ r := by linarith [h _ ht,(hj ht).2]
  have hi : phase.real S ≤ r*phase.real R := by
    obtain ⟨A,_,ha,_,rfl,_⟩ := hr
    have hb : S ⊆ (prepend true A ∩ Ici (1-r)) :=
      fun x hx => ⟨hs hx,show 1-r ≤ x by linarith [h _ hx]⟩
    simpa only [sub_sub_cancel] using
      (measureReal_mono hb).trans (high_flat ha (sub_nonneg.mpr (le_of_not_ge hh)) ht')
  linarith only [mul_le_mul_of_nonneg_left (hl.trans he) hp,hi,
    measureReal_nonneg (μ := phase) (s := S)]

end
end Tidal.Balance
