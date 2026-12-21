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

open Entropy (Point)
open Fluctuation (mark)
open Spelling (threshold)

/-- A bounded pair of split digits pays for one more common one. -/
def bulk (light : Bool) := if light then flat else pool

/-- Number n is the index of the final one, starting at zero.
A leading sequence of zeros costs no further cut parameters. -/
def choice (light : Bool) (v : ℕ → Bool) : ℕ → ℝ → Bool → ℝ
  | 0, _ => cut (bulk light) v 1
  | n+1, x =>
    if v 0 then cut (bulk light) v (n+2)
    else if v 1 then cut (row (if x ≤ 1/2 then 2 else 1)) (shift v) (n+1)
    else choice light (shift v) n (gaussMap x)

def roll (R : Set ℝ) := arc 1 (R ∩ Ici median)

def risks (light : Bool) (v : ℕ → Bool) (a b : Bool) : ℕ → Set ℝ
  | 0 => loss (bulk light) v 1 a b
  | n+1 =>
    if v 0 then loss (bulk light) v (n+2) a b
    else if v 1 then
      arc 1 (loss (row 1) (shift v) (n+1) a b) ∪ arc 2 (loss (row 2) (shift v) (n+1) a b)
    else roll (risks light (shift v) a b n)

variable {u v : ℕ → Bool} {n : ℕ} {x : ℝ} {R : Set ℝ} {a b light : Bool}

theorem roll_meas (h : MeasurableSet R) : MeasurableSet (roll R) :=
  arc_meas _ (h.inter measurableSet_Ici)

theorem roll_size (h : MeasurableSet R) : phase.real (roll R) ≤ 0.5*phase.real R := by
  rw [roll,arc_size le_rfl (h.inter measurableSet_Ici)]
  refine le_trans ((row_law le_rfl).upper (h.inter measurableSet_Ici) ?_)
    (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (by norm_num))
  intro x hx he
  have hp := hx.1
  have hs : median ≤ x := he.2
  unfold row
  rw [div_le_iff₀ (by positivity)]
  have hh : (1+median)^2 = 2 := by
    unfold median
    rw [add_sub_cancel,Real.sq_sqrt (by norm_num)]
  nlinarith [mark.1]

theorem roll_in (R : Set ℝ) : roll R ⊆ Icc (0.5:ℝ) 0.708 := by
  rintro _ ⟨x,⟨⟨_,ht⟩,hx⟩,rfl⟩
  have := hx.1
  have hg : median ≤ x := ht
  unfold gaussInv
  rw [mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [hx.2,threshold.1.1]

theorem risks_meas (light : Bool) (v : ℕ → Bool) (a b : Bool) (n : ℕ) :
    MeasurableSet (risks light v a b n) := by
  induction n generalizing v with
  | zero => exact loss_meas ..
  | succ n ih =>
    rw [risks]
    split
    · exact loss_meas ..
    split
    · exact (arc_meas _ (loss_meas ..)).union (arc_meas _ (loss_meas ..))
    exact roll_meas (ih _)

theorem choice_eq (he : ∀ i < n+1, v i = u i) (light : Bool) (x : ℝ) :
    choice light v n x = choice light u n x := by
  induction n generalizing u v x with
  | zero => exact cut_eq _ he
  | succ n ih =>
    have ht : ∀ i < n+1, shift v i = shift u i := fun i hi => he _ (by omega)
    rw [choice,choice,he 0 (by omega),he 1 (by omega),cut_eq (bulk light) he,
      cut_eq (row _) ht,ih ht]

private theorem distinct (hv : v n = true) (ht : x ∈ spell v (n+1)) : x ≠ median := by
  have he : gaussMap median = median := by
    have hi : branch 1 median = median := by
      norm_num [branch,gaussInv]
      rw [← mark.2.2,one_div,inv_inv]
    exact (congrArg gaussMap hi).symm.trans (Fluctuation.branch_gauss ⟨mark.1,mark.2.1⟩ 1)
  intro hh
  have hb : gaussMap^[n] x < median := of_decide_eq_true ((ht n (by omega)).trans hv)
  rw [hh,Function.iterate_fixed he] at hb
  exact lt_irrefl _ hb

theorem included (hx : Point x) (hv : v n = true) (ht : x ∈ spell v (n+1))
    (hr : gaussMap^[n+1] x ∈ risk (choice light v n x) a b) :
    x ∈ risks light v a b n := by
  induction n generalizing v x with
  | zero => exact ⟨ht,hr⟩
  | succ n ih =>
    have hne := distinct hv ht
    rw [Fresh.cons] at ht
    rw [risks]
    rw [choice] at hr
    by_cases h0 : v 0 = true
    · rw [if_pos h0] at hr ⊢
      exact ⟨by rw [Fresh.cons]; exact ht,hr⟩
    rw [if_neg h0] at hr ⊢
    have h1 : median ≤ x := le_of_not_gt (fun h => h0 (ht.1.symm.trans (decide_eq_true h)))
    have hg : Point (gaussMap x) := hx.iter 1
    rw [Function.iterate_succ_apply] at hr
    rcases Spelling.entry_digit hx h1 with hh|hh
    · have he : 1/2 < x := by
        rw [← one_div_one_div x,hh]
        exact one_div_lt_one_div_of_lt (by linarith [hg.1.1]) (by linarith [hg.1.2])
      have hw : gaussInv 1 (gaussMap x) = x := by rw [gaussInv,← hh,one_div_one_div]
      by_cases h : v 1 = true
      · rw [if_pos h,if_neg he.not_ge] at hr
        rw [if_pos h]
        exact .inl ⟨_,⟨⟨ht.2,hr⟩,hg.1⟩,hw⟩
      rw [if_neg h] at hr ⊢
      have ht' : median ≤ gaussMap x :=
        le_of_not_gt (fun hc => h ((ht.2 0 (by omega)).symm.trans (decide_eq_true hc)))
      exact ⟨_,⟨⟨ih hg (v := shift v) hv ht.2 hr,ht'⟩,hg.1⟩,hw⟩
    have he : x ≤ 1/2 := by
      rw [← one_div_one_div x,hh]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [hg.1.1])
    have hy := one_div_lt_one_div_of_lt mark.1 (h1.lt_of_ne hne.symm)
    rw [mark.2.2] at hy
    have ht' : gaussMap x < median := by linarith
    have hb : v 1 = true := (ht.2 0 (by omega)).symm.trans (decide_eq_true ht')
    rw [if_pos hb,if_pos he] at hr
    rw [if_pos hb]
    exact .inr ⟨_,⟨⟨ht.2,hr⟩,hg.1⟩,by rw [gaussInv,← hh,one_div_one_div]⟩

end
end Tidal.Balance
