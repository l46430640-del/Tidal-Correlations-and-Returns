import Tidal.Alternation.Normalization
import Tidal.Alternation.Constant

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Fluctuation
open Deviation (mbit bit median)
open Spelling (alternating peak)
open scoped Classical

open Spelling (rate peak_pos)
variable {r t : ℝ}

theorem score_zero (k : ℕ) : score 0 (stroke k) = peak k/(2*log 2) := by
  rw [length (stroke_meas _),Spelling.exact_peak,stroke_eq]
  rfl

private theorem extend {i j : ℕ} (hr : 0 ≤ r)
    (h : ∀ t ∈ I, score t (stroke (i+1)) ≤ r*score t (stroke (j+1))) (k : ℕ) :
    peak (i+k+1) ≤ r*peak (j+k+1) := by
  have hv := prefix_bound hr i j h k 0 (by simp [I])
  rwa [score_zero,score_zero,← mul_div_assoc,div_le_div_iff_of_pos_right
    (mul_pos two_pos log_two_pos)] at hv

theorem relative (ht : t ∈ I) (i : ℕ) :
    score t (stroke (i+1)) ∈ Icc
      (114/125*peak (i+1)/median*score t (stroke 1))
      (41/40*peak (i+1)/median*score t (stroke 1)) := by
  have ha := mark.1
  have hc := log_two_pos
  have hu := ht.1
  have hp : 0 < 1+t*median := by positivity
  have hn := normalized ht i
  rw [score_zero] at hn
  rw [base_score ht]
  constructor
  · refine le_trans ?_ ((div_le_iff₀' hp).mpr hn.1)
    exact le_of_eq (by field_simp)
  refine ((le_div_iff₀' hp).mpr hn.2).trans ?_
  exact le_of_eq (by field_simp)

/-- The shared endpoint of two alternating words is one bit.
Normalize before concatenating them. -/
theorem overlap (i k : ℕ) :
    peak (i+k+1) ∈ Icc (114/125*peak (i+1)/median*peak (k+1))
      (41/40*peak (i+1)/median*peak (k+1)) := by
  have hp := peak_pos (i+1)
  have ha := mark.1
  constructor
  · have he : 0 < 114/125*peak (i+1)/median := by positivity
    have h (t : ℝ) (ht : t ∈ I) : score t (stroke (0+1)) ≤
        (114/125*peak (i+1)/median)⁻¹*score t (stroke (i+1)) :=
      (le_inv_mul_iff₀ he).mpr (relative ht i).1
    rw [← le_inv_mul_iff₀ he]
    simpa only [zero_add] using extend (inv_nonneg.mpr he.le) h k
  have he : 0 < 41/40*peak (i+1)/median := by positivity
  simpa only [zero_add] using extend (i := i) (j := 0) he.le (fun _ ht => (relative ht i).2) k

private theorem between_powers {i : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ k, peak (i+k+1) ∈ Icc (a*peak (k+1)) (b*peak (k+1))) :
    a ≤ exp (-rate*i) ∧ exp (-rate*i) ≤ b := by
  have hi (n : ℕ) :
      peak (i*n+1) ∈ Icc (peak 1*a^n) (peak 1*b^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Nat.add_comm (i*n),pow_succ',pow_succ',mul_left_comm,
        mul_left_comm (peak 1)]
      obtain ⟨hl,hu⟩ := h (i*n)
      exact ⟨(mul_le_mul_of_nonneg_left ih.1 ha.le).trans hl,
        hu.trans (mul_le_mul_of_nonneg_left ih.2 hb.le)⟩
  have hv (n : ℕ) : peak (i*n+1) ∈ Icc (exp (-rate)/384*exp (-rate*i)^n)
      (48*exp (-rate)*exp (-rate*i)^n) := by
    have ht := Spelling.exponential (i*n+1)
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,mul_add,mul_one,← mul_assoc,
      mul_comm _ (n:ℝ),exp_add,exp_nat_mul] at ht
    constructor <;> linarith only [ht.1,ht.2]
  exact ⟨scale (peak_pos _) (exp_pos _) (fun n => (hi n).1.trans (hv n).2),
    scale (by positivity) hb (fun n => (hv n).1.trans (hi n).2)⟩

theorem calibrated_succ (i : ℕ) :
    peak (i+1) ∈ Icc (1.02*exp (-rate*(i+1))) (23/20*exp (-rate*(i+1))) := by
  have ha := mark.1
  have hp := peak_pos (i+1)
  obtain ⟨h₁,h₂⟩ := between_powers (i := i) (by positivity) (by positivity) (overlap i)
  have hu := (div_le_iff₀ ha).mp h₁
  have hl := (le_div_iff₀ ha).mp h₂
  have ht : median ≤ 114/125*(23/20*exp (-rate)) := by
    linarith only [cut_range.2,exponent.1]
  have hh : 1.02*(41/40)*exp (-rate) ≤ median := by
    linarith only [cut_range.1,exponent.2]
  rw [mul_add,mul_one,exp_add]
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_right hh (exp_pos (-rate*i)).le]
  linarith only [hu,mul_le_mul_of_nonneg_right ht (exp_pos (-rate*i)).le]

theorem calibrated (k : ℕ) :
    peak k ∈ Icc (exp (-rate*k)) (23/20*exp (-rate*k)) := by
  cases k with
  | zero => norm_num [Spelling.empty]
  | succ i =>
    rw [Nat.cast_succ]
    obtain ⟨hl,hu⟩ := calibrated_succ i
    exact ⟨(le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 1.02)).trans hl,hu⟩

end
end Tidal.Alternation
