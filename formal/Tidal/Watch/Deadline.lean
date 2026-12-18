import Tidal.Watch.Twos

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

variable {x y z r ε : ℝ} {i j n : ℕ}

private theorem turn (hx : Point x) (h₂ : digit x i = 2) :
    (gaussMap^[i] x < median ↔ median < gaussMap^[i+1] x) ∧
    (median < gaussMap^[i] x ↔ gaussMap^[i+1] x < median) := by
  have hp := mul_pos (hx.iter i).1.1 median_reciprocal.1
  constructor
  · rw [← sub_neg, two_distance hx h₂,← neg_pos,← mul_neg,
      mul_pos_iff_of_pos_left hp,neg_sub,sub_pos]
  rw [← sub_pos, two_distance hx h₂,mul_pos_iff_of_pos_left hp,sub_pos]

private theorem repeats (hx : Point x) (h₁ : digit x (i+1) = 2)
    (h₂ : digit x (i+2) = 2) : future x i = future x (i+2) := by
  have he := (turn hx h₁).1.trans (turn hx h₂).2
  exact decide_eq_decide.mpr he

/-- The last index, numbered from zero, of a guaranteed length
other than two. The default is zero even for an empty prefix. -/
def last (z : ℝ) (D : ℕ) := Nat.findGreatest (fun i => i < D ∧ digit z i ≠ 2) D

private theorem since_last (hi : last z n < i) (hd : i < n) : digit z i = 2 := by
  exact by_contra fun he => (Nat.findGreatest_is_greatest hi hd.le) ⟨hd,he⟩

private theorem after (hz : z ∈ input r ε) (h : common future r ε < common digit r ε)
    (hl : last z (common digit r ε) < common future r ε) :
    let B := common future r ε
    B = last z (common digit r ε)+1 ∧ IsLeast (gaussMap^[B] '' input r ε) median := by
  let J := last z (common digit r ε)
  let B := common future r ε
  have aux {w : ℝ} (hw : w ∈ input r ε) {k : ℕ} (hk : J < k) (hk' : k ≤ B) :
      digit w k = 2 :=
    (correct hw hz (hk'.trans_lt h)).trans (since_last hk (hk'.trans_lt h))
  obtain ⟨x,hx,y,hy,hh⟩ := missed h
  change future x B ≠ future y B at hh
  have hB : J < B := hl
  refine ⟨?_,?_⟩
  · change B = J+1
    by_contra hn
    have step (w) (hw : w ∈ input r ε) : future w (B-2) = future w B := by
      have e : B-2+2 = B := by omega
      simpa only [e] using repeats (i := B-2) hw.1
        (aux hw (by omega) (by omega)) (aux hw (by omega) (by omega))
    exact hh ((step x hx).symm.trans ((correct hx hy (show B-2 < common future r ε from
      show B-2 < B by omega)).trans (step y hy)))
  have split : ¬(median < gaussMap^[B] x ↔ median < gaussMap^[B] y) := by
    intro he
    apply hh
    exact decide_eq_decide.mpr (((turn hx.1 (aux hx hB le_rfl)).2.symm.trans he).trans
      (turn hy.1 (aux hy hB le_rfl)).2)
  have same (w) (hw : w ∈ input r ε) : gaussMap^[B] w < median ↔ gaussMap^[B] x < median := by
    have hh' := correct hw hx (F := future) (n := B-1) (show B-1 < B by omega)
    rw [future,future,show B-1+1 = B by omega] at hh'
    exact decide_eq_decide.mp hh'
  have low : median ≤ gaussMap^[B] x := by
    by_contra! ht
    exact split (iff_of_false ht.not_gt ((same y hy).mpr ht).not_gt)
  have eq : gaussMap^[B] x = median ∨ gaussMap^[B] y = median := by
    have low' := not_lt.mp (mt (same y hy).mp low.not_gt)
    exact or_iff_not_imp_left.mpr fun hx' => by
      by_contra hy'
      exact split (iff_of_true (lt_of_le_of_ne low (Ne.symm hx')) (lt_of_le_of_ne low' (Ne.symm hy')))
  refine ⟨eq.elim (fun e => ⟨x,hx,e⟩) (fun e => ⟨y,hy,e⟩),?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact not_lt.mp (mt (same w hw).mp low.not_gt)

/-- Only two extra tests can be needed after reading the integers.
The extra one is solely an endpoint tie. -/
theorem deadlines (hz : z ∈ input r ε) :
    let B := common future r ε
    let D := common digit r ε
    let J := last z D
    B = D ∨ B = J ∨ (B = J+1 ∧ IsLeast (gaussMap^[B] '' input r ε) median) := by
  rcases (shorter r ε).eq_or_lt with h|h
  · exact Or.inl h
  right
  rcases lt_trichotomy (last z (common digit r ε)) (common future r ε) with hl|hl|hl
  · exact Or.inr (after hz h hl)
  · exact Or.inl hl.symm
  have he := (Nat.findGreatest_eq_iff.mp
    (show Nat.findGreatest (fun i => i < common digit r ε ∧ digit z i ≠ 2)
      (common digit r ε) = last z (common digit r ε) from rfl)).2.1 (Nat.ne_zero_of_lt hl)
  exact False.elim (he.2 (twos hz hl he.1))

end
end Tidal.Watch
