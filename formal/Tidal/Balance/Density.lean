import Tidal.Balance.Cap

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Spelling (threshold)

variable {R A : Set ℝ} {r h : ℝ}

theorem Shape.whole (hr : Shape R) (hh : 3 ≤ h) :
    h*load (bank h) R ≤ load pool R := by
  have hp : 1 ≤ h := by linarith
  rw [← load_mul]
  refine load_le ((bank_law hp).mul (by linarith)) pool_law hr.meas (fun x hx _ ht => ?_)
  obtain ⟨s,hs,rfl⟩ := exists_nonneg_add_of_le hh
  exact decrease le_rfl hs ⟨hx.1.le,by linarith [hr.lt ht,threshold.1.2]⟩

private theorem price (hh : 3 ≤ h) (hr : 0 ≤ r) (ht : r ≤ median) :
    squares h*0.52*(1+r)*(h+r) ≤ 1 := by
  have hd : r ≤ 0.4143 := by linarith [threshold.1.2]
  refine le_trans (b := approx 4 h*0.52*(1+0.4143)*(h+0.4143)) ?_ ?_
  · have := squares_pos (by linarith : 2 ≤ h)
    have hv := (bounds (by linarith : 2 ≤ h)).2
    have := this.trans_le hv
    gcongr
  obtain ⟨s,hs,rfl⟩ := exists_nonneg_add_of_le hh
  unfold approx
  field_simp
  nlinarith

/-- The removed part of the first digit pays for the reduction of
the enclosing interval, even for an arbitrarily small cut. -/
private theorem gain (ha : MeasurableSet A) (hh : 3 ≤ h) (hr : 0 ≤ r) (ht : r ≤ median) :
    r*load (bank h) (prepend true A) ≤
      (h+r)*load (row h) (prepend true A ∩ Iio r) := by
  let R := prepend true A
  have hp : 1 ≤ h := by linarith
  have hm : MeasurableSet R := measurable true ha
  have hu : load (bank h) R ≤ squares h*phase.real R :=
    (bank_law hp).upper hm (fun _ hx _ => squares_anti hp (le_add_of_nonneg_right hx.1.le))
  have hv : 1/(h+r)^2*phase.real (R ∩ Iio r) ≤ load (row h) (R ∩ Iio r) := by
    apply (row_law hp).lower (hm.inter measurableSet_Iio)
    intro x hx hg
    have hx' : x < r := hg.2
    have := hx.1
    unfold row
    gcongr
  have hg : r*load (bank h) R ≤ r*(squares h*0.52)*phase.real A := by
    rw [mul_assoc r,mul_assoc (squares h)]
    exact mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left (small_density ha)
        (squares_pos (by linarith : 2 ≤ h)).le)) hr
  refine hg.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (low_flat ha hr ht) (by positivity)) (by positivity))
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (price hh hr ht) hr,price hh hr ht]

theorem Shape.density (hs : Shape R) (hh : 3 ≤ h) (hr : r ∈ Icc (0:ℝ) 1) :
    (h+r)*phase.real (cap h r R) ≤ load pool R := by
  have hm := hs.meas
  have hi : 1 ≤ h := by linarith
  have hv : 0 < h+r := by linarith [hr.1]
  refine (mul_le_mul_of_nonneg_left (cap_size hi r hm) hv.le).trans ?_
  by_cases ht : r ≤ median
  · have hh' := hs.whole hh
    obtain ⟨A,B,ha,_,rfl,_⟩ := hs
    have hg := gain ha hh hr.1 ht
    have he := charge_gain (by linarith : 2 ≤ h) r (prepend true A)
    linarith only [hh',hg,congrArg ((h+r)*·) he]
  have he : load (charge h r) R = load (bank (h+1)) R := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [charge,indicator_of_notMem (show x ∉ Ici r from
      (lt_trans (hs.lt hx) (lt_of_not_ge ht)).not_ge),add_zero]
  rw [he]
  exact (mul_le_mul_of_nonneg_right (by linarith [hr.2] : h+r ≤ h+1)
    ((bank_law (by linarith : 1 ≤ h+1)).nonneg _)).trans (hs.whole (by linarith))

end
end Tidal.Balance
