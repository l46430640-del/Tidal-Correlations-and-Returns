import Tidal.Balance.Choice
import Tidal.Balance.Room
import Tidal.Balance.Pooled

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Spelling (peak_pos)

variable {v : ℕ → Bool} {n j : ℕ} {a b : Bool} {S T : Set ℝ} {E : ℝ}

theorem Bundle.mono (hb : Bundle E b S) (hs : T ⊆ S) : Bundle E b T := by
  cases hb with
  | one h hh he => exact .one (hs.trans h) hh he
  | two h hh hl eh el => exact .two (hs.trans h) hh hl eh el
  | more h hw ha ew => exact .more (hs.trans h) hw ha ew

theorem Bundle.zero (hb : Bundle E false S) (he : 0 < E) : phase.real S ≤ 0.854*E := by
  cases hb with
  | two hs hh hl eh el => linarith only [covered hh hl hs,eh,el]
  | more hs _ _ ew => linarith only [measureReal_mono (μ := phase) hs,ew,he]

theorem main_cover (hv : v n = true) (hj : tally v (n+1) = j) (a b : Bool) :
    Bundle (Warning.error j) (v 0) (risks false v a b n) := by
  have hp := price_pos (show 0 < j from hj ▸ last_pos hv)
  induction n generalizing v with
  | zero =>
    rw [hv]
    exact .one Subset.rfl (shaped pool hv 0 _ _) (pool_loss hv hv hj a b)
  | succ n ih =>
    rw [risks]
    cases h : v 0 with
    | true =>
      rw [if_pos rfl]
      exact .one Subset.rfl (shaped pool h _ _ _) (pool_loss h hv hj a b)
    | false =>
      rw [if_neg Bool.false_ne_true]
      rw [tally_cons,h,if_neg Bool.false_ne_true,zero_add] at hj
      have hv' : shift v n = true := hv
      by_cases hh : v 1 = true
      · rw [if_pos hh]
        have hu : shift v 0 = true := hh
        exact .two Subset.rfl (shaped (row 1) hu _ a b) (shaped (row 2) hu _ a b)
          (row_loss (.inl ⟨rfl,rfl⟩) hu hv' hj a b) (row_loss (.inr ⟨rfl,rfl⟩) hu hv' hj a b)
      rw [if_neg hh]
      have ht := ih hv' hj
      rw [show shift v 0 = false from Bool.eq_false_iff.mpr hh] at ht
      refine .more Subset.rfl (roll_meas (risks_meas ..)) (roll_in _) ?_
      linarith only [hp,ht.zero hp,roll_size (risks_meas false (shift v) a b n)]

theorem extra_cover (hv : v n = true) (hj : tally v (n+1) = j)
    (hs : S ⊆ risks true v a b n) : Short j (v 0) S := by
  induction n generalizing v S with
  | zero =>
    exact ⟨(measureReal_mono hs).trans (light hv hj a b),fun h =>
      Bool.false_ne_true (h.symm.trans hv) |>.elim⟩
  | succ n ih =>
    rw [risks] at hs
    by_cases h : v 0 = true
    · rw [if_pos h] at hs
      exact ⟨(measureReal_mono hs).trans (light hv hj a b),fun h' =>
        Bool.false_ne_true (h'.symm.trans h) |>.elim⟩
    rw [if_neg h] at hs
    rw [tally_cons,if_neg h,zero_add] at hj
    have hv' : shift v n = true := hv
    have hp := peak_pos j
    by_cases hh : v 1 = true
    · rw [if_pos hh] at hs
      have hu : shift v 0 = true := hh
      have ht := shaped (row 1) hu n a b
      have hl := shaped (row 2) hu n a b
      have h' := row_light hu hv' hj a b
      refine ⟨by linarith only [hp,covered ht hl hs,h'.1,h'.2],fun _ hc => ?_⟩
      have he : S ⊆ arc 1 (loss (row 1) (shift v) (n+1) a b) := fun x hx =>
        (hs hx).resolve_right fun ha => (hc x hx).not_ge (hl.low ha).2
      exact (measureReal_mono he).trans ((arc_size le_rfl ht.meas).trans_le h'.1)
    rw [if_neg hh] at hs
    have hi := (ih hv' hj Subset.rfl).price
    have hr := (measureReal_mono (μ := phase) hs).trans (roll_size (risks_meas ..))
    exact ⟨by linarith only [hp,hi,hr],fun _ _ => by linarith only [hp,hi,hr]⟩

end
end Tidal.Balance
