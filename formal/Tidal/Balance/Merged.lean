import Tidal.Balance.Envelope
import Tidal.Spelling.Between

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Entropy (Point digit cyl Q Q_pos)
open Spelling (Financed periphery past past_range recip threshold)
open Fluctuation (mark)

variable {b : Bool} {x y σ L E T δ : ℝ} {n : ℕ} {S : Set ℝ}

theorem entry (hy : Point y) (hb : letter y n = true) (ht : letter y (n+1) = b) :
    startDigit b ≤ digit y n := by
  have he : gaussMap^[n] y < median := of_decide_eq_true hb
  have hg := one_div_lt_one_div_of_lt (hy.iter n).1.1 he
  rw [hy.reciprocal,mark.2.2] at hg
  cases b
  · have h : 1 < (digit y n : ℝ) := by linarith [(hy.iter (n+1)).1.2,mark.1]
    exact_mod_cast (show 1 < digit y n by exact_mod_cast h)
  have hh : gaussMap^[n+1] y < median := of_decide_eq_true ht
  have h : 2 < (digit y n : ℝ) := by linarith
  exact_mod_cast (show 2 < digit y n by exact_mod_cast h)

theorem first_bit (hx : Point x) (hd : (3:ℝ) ≤ digit x n) : letter x n = true := by
  have ht : 3 ≤ 1/gaussMap^[n] x := by linarith only [hd,hx.reciprocal n,(hx.iter (n+1)).1.1]
  exact decide_eq_true (show gaussMap^[n] x < median by
    linarith [(le_div_iff₀ (hx.iter n).1.1).mp ht,threshold.1.1])

/-- When one bounded new digit occurs, the residual 1/T at the
base point is negligible compared with the available interval. -/
theorem merged (hf : Financed σ x n S L True) (hl : 0 ≤ L)
    (ha : ∀ y ∈ S, Point y) (hc : ∀ y ∈ S, y ∈ cyl x n)
    (hb : ∀ y ∈ S, letter y n = true) (ht : ∀ y ∈ S, letter y (n+1) = b)
    (hT : 0 < T) (hd : T ≤ digit x n) (hg : ∃ y ∈ S, digit y n < 10000)
    (he : 0 < E) (hδ : 0 < δ) (hu : (E+δ)*10002 ≤ δ*T)
    (hs : Bundle E b (gaussMap^[n+1] '' S)) :
    volume S ≤ ENNReal.ofReal ((E+δ)*L) := by
  let C := Q x n^2*L+1/T
  let p := past x n
  let F (y) := 1/(recip y n+p)
  have hp : 0 ≤ p := (past_range x n).1
  have hq := sq_pos_of_pos (Q_pos x n)
  have hi : 0 < C := by unfold C; positivity
  have hv (y) (hy : y ∈ S) : F y ≤ C := periphery hT hf ha hc hd hy
  have hw : volume (F '' S) ≤ ENNReal.ofReal (E*C) := by
    apply pooled hs he hp hi
    rintro _ ⟨y,hy,rfl⟩
    have hm := ha y hy
    have hh : 0 < recip y n+p := add_pos_of_pos_of_nonneg (one_div_pos.mpr (hm.iter n).1.1) hp
    have hh' := one_div_le_one_div_of_le (one_div_pos.mpr hh) (hv y hy)
    rw [one_div_one_div,recip,hm.reciprocal,add_right_comm] at hh'
    refine ⟨_,_,entry hm (hb _ hy) (ht _ hy),mem_image_of_mem _ hy,(hm.iter _).1,hh',?_⟩
    unfold F recip
    rw [hm.reciprocal,add_right_comm]
  obtain ⟨v,hv',hdv⟩ := hg
  have hs' : (digit v n:ℝ) < 10000 := by exact_mod_cast hdv
  have hh : 0 < recip v n+p :=
    add_pos_of_pos_of_nonneg (one_div_pos.mpr ((ha _ hv').iter n).1.1) hp
  have hc' : 1/10002 ≤ C := by
    refine le_trans (one_div_le_one_div_of_le hh ?_) (hv v hv')
    rw [recip,(ha _ hv').reciprocal]
    linarith only [hs',((ha _ hv').iter (n+1)).1.2,show p ≤ 1 from (past_range x n).2]
  have hj : (E+δ)/T ≤ δ*C := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc' hδ.le)
    field_simp
    linarith only [hu]
  refine (Spelling.pull (F := F) (by positivity : 0 ≤ 1/Q x n^2) ?_).trans
    ((mul_le_mul_right hw _).trans ?_)
  · intro y hy z hz
    rw [one_div,le_inv_mul_iff₀ hq]
    exact (Spelling.coordinate (ha _ hy) (ha _ hz) (hc _ hy) (hc _ hz)).le
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [one_div,inv_mul_le_iff₀ hq]
  rw [div_eq_mul_one_div (E+δ)] at hj
  unfold C at hj ⊢
  linarith only [hj]

end
end Tidal.Balance
