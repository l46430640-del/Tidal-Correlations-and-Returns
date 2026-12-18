import Tidal.Spelling.Headroom
import Tidal.Spelling.Exit

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Fresh (spell)
open Subsequence (letter)

variable {x y z v P σ : ℝ} {n k d : ℕ} {b : Bool}

structure Prior (σ : ℝ) (n : ℕ) (y z : ℝ) : Prop where
  point : Point y
  other : Point z
  digits : digit y n ≠ digit z n
  bits : letter y (n+1) = letter z (n+1)
  oriented : 0 < Streak.side σ n * (gaussMap^[n] y-gaussMap^[n] z)

def toward (σ : ℝ) (n : ℕ) := decide (0 < Streak.side σ n)

theorem room_range (up : Bool) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hb : bit t = b) :
    room up b t ∈ Icc (2/5:ℝ) 1 := by
  cases b
  · have hh := le_of_not_gt (of_decide_eq_false hb)
    change median ≤ t at hh
    cases up <;> simp only [room,Bool.false_eq_true,if_false,if_true] <;>
      constructor <;> linarith [ht.2,threshold.1.1]
  have hh : t < median := of_decide_eq_true hb
  cases up <;> simp only [room,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith [ht.1,threshold.1.2]

theorem Prior.distance (h : Prior σ n y z) (hb : letter y (n+1) = b) :
    room (toward σ n) b (gaussMap^[n+1] y) ≤ |recip y n-recip z n| ∧
      (toward σ n = false → recip z n ≤ recip y n) := by
  have ht := h.bits.symm.trans hb
  have hy := (h.point.iter (n+1)).1
  have hz := (h.other.iter (n+1)).1
  rcases mul_pos_iff.mp h.oriented with h'|h'
  · have hu := one_div_lt_one_div_of_lt (h.other.iter n).1.1 (sub_pos.mp h'.2)
    rw [h.point.reciprocal,h.other.reciprocal] at hu
    have hd : (digit y n:ℝ)+1 ≤ digit z n := by
      rcases h.digits.lt_or_gt with hh|hh
      · exact_mod_cast hh
      have : (digit z n:ℝ)+1 ≤ digit y n := by exact_mod_cast hh
      linarith only [this,hu,hy.1,hz.2]
    rw [toward,decide_eq_true h'.1,recip,recip,h.point.reciprocal,h.other.reciprocal,
      abs_sub_comm,abs_of_pos (sub_pos.mpr hu)]
    refine ⟨?_,by simp⟩
    cases b
    · have hh : median ≤ gaussMap^[n+1] z := le_of_not_gt (of_decide_eq_false ht)
      simp only [room,if_true,Bool.false_eq_true,if_false]
      linarith only [hd,hh]
    simp only [room,if_true]
    linarith only [hd,hz.1]
  have hu := one_div_lt_one_div_of_lt (h.point.iter n).1.1 (sub_neg.mp h'.2)
  rw [h.point.reciprocal,h.other.reciprocal] at hu
  have hd : (digit z n:ℝ)+1 ≤ digit y n := by
    rcases h.digits.lt_or_gt with hh|hh
    · have : (digit y n:ℝ)+1 ≤ digit z n := by exact_mod_cast hh
      linarith only [this,hu,hy.2,hz.1]
    exact_mod_cast hh
  rw [toward,decide_eq_false h'.1.not_gt,recip,recip,h.point.reciprocal,h.other.reciprocal,
    abs_of_pos (sub_pos.mpr hu)]
  refine ⟨?_,fun _ => hu.le⟩
  cases b
  · simp only [room,Bool.false_eq_true,if_false]
    linarith only [hd,hz.2]
  have hh : gaussMap^[n+1] z < median := of_decide_eq_true ht
  simp only [room,Bool.false_eq_true,if_false,if_true]
  linarith only [hd,hh]

private theorem rise {q p a c : ℝ} (hp : 0 < a)
    (ha : 1 ≤ (p-q)*a) (hc : 1 ≤ q*|a-c|) : a*c ≤ p*|a-c| * a^2 := by
  have ht := mul_le_mul_of_nonneg_right ha (abs_nonneg (a-c))
  have hu := mul_le_mul_of_nonneg_right hc hp.le
  have hv : c ≤ p*|a-c| * a := by linarith only [ht,hu,neg_le_abs (a-c)]
  linarith only [mul_le_mul_of_nonneg_left hv hp.le]

/-- A bounded first digit buys another one in the target word.
This covers the distortion even at digit one. -/
theorem Prior.bounded (h : Prior σ n y z) (hb : letter y (n+1) = b) (hp : 0 ≤ P) :
    (recip y n+P)*(recip z n+P) ≤ (if b then 11/4 else 3) *
      |recip y n-recip z n| * (recip y n+P)^2 := by
  obtain ⟨hd,he⟩ := h.distance hb
  have hr := room_range (toward σ n) (h.point.iter (n+1)).1 hb
  have hh : (1:ℝ) ≤ digit y n := by
    exact_mod_cast (show 1 ≤ digit y n by rw [← h.point.nat_digit]; exact (Entropy.digits y n).pos)
  have hu : 1 ≤ recip y n+P := by
    rw [recip,h.point.reciprocal]
    linarith only [hp,hh,(h.point.iter (n+1)).1.1]
  have hx := one_pos.trans_le hu
  cases ht : toward σ n
  · have ht' : 1 ≤ (if b then 11/4 else 3)*|recip y n-recip z n| := by
      split <;> linarith only [hr.1,hd]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left (he ht) P) hx.le).trans
      (by rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg _) ht')
  rw [ht,room,if_pos rfl] at hd
  rw [← add_sub_add_right_eq_sub (recip y n) (recip z n) P]
  cases b with
  | true =>
    rw [if_pos rfl]
    have ht' : gaussMap^[n+1] y < median := of_decide_eq_true hb
    rw [if_pos rfl] at hd
    refine rise (q := 7/4) hx (by linarith) ?_
    rw [add_sub_add_right_eq_sub]
    linarith only [hd,ht',threshold.1.2]
  | false =>
    rw [if_neg Bool.false_ne_true] at hd ⊢
    rcases le_or_gt (gaussMap^[n+1] y) (3/4) with ht'|ht'
    · refine rise (q := 2) hx (by linarith) ?_
      rw [add_sub_add_right_eq_sub]
      linarith only [hd,ht',threshold.1.1]
    refine rise (q := 17/7) hx ?_ ?_
    · rw [recip,h.point.reciprocal]
      linarith only [ht',hh,hp]
    rw [add_sub_add_right_eq_sub]
    linarith only [hd,(h.point.iter (n+1)).1.2,threshold.1.1]

end
end Tidal.Spelling
