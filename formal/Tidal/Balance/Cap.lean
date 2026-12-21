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

/-- A fan of inverse digits cut by a physical interval. Only its first
row is incomplete. -/
def cap (h r : ℝ) (R : Set ℝ) :=
  fan (h+1) R ∪ arc h (R ∩ Ici r)

def charge (h r x : ℝ) :=
  bank (h+1) x + (Ici r).indicator (row h) x

variable {h r x a : ℝ} {S R : Set ℝ}

theorem charge_law (hh : 1 ≤ h) (r : ℝ) : Law (charge h r) := by
  have ht := bank_law (by linarith : 1 ≤ h+1)
  have hv := (row_law hh).marked (Ici r) measurableSet_Ici
  obtain ⟨b,hb⟩ := ht.bound
  obtain ⟨c,hc⟩ := hv.bound
  exact ⟨ht.meas.add hv.meas,fun _ hx => add_nonneg (ht.pos _ hx) (hv.pos _ hx),
    b+c,fun _ hx => add_le_add (hb _ hx) (hc _ hx)⟩

theorem cap_size (hh : 1 ≤ h) (r : ℝ) (hr : MeasurableSet R) :
    phase.real (cap h r R) ≤ load (charge h r) R := by
  have ht := bank_law (by linarith : 1 ≤ h+1)
  have hv := (row_law hh).marked (Ici r) measurableSet_Ici
  unfold charge
  rw [cap,load,integral_add ht.int.integrableOn hv.int.integrableOn,
    setIntegral_indicator measurableSet_Ici]
  apply (measureReal_union_le _ _).trans
  rw [fan_size (by linarith) hr,arc_size hh (hr.inter measurableSet_Ici)]
  exact le_rfl

theorem charge_eq (hh : 2 ≤ h) (hx : x ∈ J) (r : ℝ) :
    charge h r x + (Iio r).indicator (row h) x = bank h x := by
  rw [charge,bank,bank,add_right_comm h 1 x,squares_next (by linarith [hx.1] : 2 ≤ h+x)]
  rcases lt_or_ge x r with ht|ht
  · rw [indicator_of_notMem (show x ∉ Ici r from ht.not_ge),indicator_of_mem (show x ∈ Iio r from ht)]
    simp [row,add_comm]
  rw [indicator_of_mem (show x ∈ Ici r from ht),indicator_of_notMem (show x ∉ Iio r from ht.not_gt)]
  simp [row,add_comm]

theorem charge_gain (hh : 2 ≤ h) (r : ℝ) (R : Set ℝ) :
    load (charge h r) R + load (row h) (R ∩ Iio r) = load (bank h) R := by
  have ht : 1 ≤ h := by linarith
  have hv := (row_law ht).marked (Iio r) measurableSet_Iio
  rw [load,load,load,← setIntegral_indicator measurableSet_Iio,
    ← integral_add (charge_law ht r).int.integrableOn hv.int.integrableOn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae inside] with x hx
  exact charge_eq hh hx r

theorem charge_above (hh : 2 ≤ h) (hr : MeasurableSet R) (ht : 1 ≤ h+a)
    (ha : ∀ t ∈ R, (r ≤ t → a ≤ t) ∧ a ≤ 1+t) :
    load (charge h r) R ≤ squares (h+a)*phase.real R := by
  apply (charge_law (by linarith : 1 ≤ h) r).upper hr
  intro x hx h
  obtain ⟨hv,hw⟩ := ha x h
  rcases lt_or_ge x r with hg|hg
  · rw [charge,indicator_of_notMem (show x ∉ Ici r from hg.not_ge),add_zero]
    exact squares_anti ht (by linarith)
  have he := charge_eq hh hx r
  rw [indicator_of_notMem (show x ∉ Iio r from hg.not_gt),add_zero] at he
  rw [he]
  exact squares_anti ht (by linarith [hv hg])

theorem cap_mono (h r : ℝ) (hs : S ⊆ R) : cap h r S ⊆ cap h r R :=
  union_subset_union (iUnion_mono (fun _ => image_mono (fun _ hx => ⟨hs hx.1,hx.2⟩)))
    (image_mono (fun _ hx => ⟨⟨hs hx.1.1,hx.1.2⟩,hx.2⟩))

theorem cap_union (h r : ℝ) (S R : Set ℝ) :
    cap h r (S ∪ R) ⊆ cap h r S ∪ cap h r R := by
  simp only [cap,fan,arc,union_inter_distrib_right,image_union,iUnion_union_distrib]
  exact le_of_eq (by ac_rfl)

theorem cap_open (hh : 1 ≤ h) : cap h r R ⊆ J :=
  union_subset (fan_open (by linarith)) (arc_open hh)

theorem cap_enter {d : ℕ} {t : ℝ} (ht : t ∈ S) (hj : t ∈ J)
    (hr : h+r ≤ h+d+t) : 1/(h+d+t) ∈ cap h r S := by
  cases d with
  | zero =>
    right
    exact ⟨t,⟨⟨ht,by simp only [mem_Ici]; push_cast at hr; linarith⟩,hj⟩,
      by rw [Nat.cast_zero,add_zero]; rfl⟩
  | succ d =>
    left
    refine mem_iUnion.mpr ⟨d,t,⟨ht,hj⟩,?_⟩
    unfold gaussInv
    push_cast
    ring

end
end Tidal.Balance
