import Tidal.Spelling.Plan

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Fresh (spell)
open Subsequence (letter)

variable {x y z σ K L : ℝ} {n k d : ℕ} {S : Set ℝ} {u : ℕ → Bool}

def past (x : ℝ) (n : ℕ) := (gaussDenoms (digits x) n).2 / Q x n

theorem past_range (x : ℝ) (n : ℕ) : past x n ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (gaussDenoms_bounds _ _).2.1 (Q_pos ..).le,
    (div_le_one (Q_pos ..)).mpr (gaussDenoms_bounds _ _).2.2⟩

private theorem factor (x : ℝ) (n : ℕ) (y : ℝ) :
    scale x n y = (recip y n+past x n)*Q x n := by
  rw [past,add_mul,div_mul_cancel₀ _ (Q_pos ..).ne']
  rfl

theorem coordinate (hy : Point y) (hz : Point z) (ha : y ∈ cyl x n) (hb : z ∈ cyl x n) :
    Q x n^2 * |y-z| = |1/(recip y n+past x n)-1/(recip z n+past x n)| := by
  have hp := (past_range x n).1
  have h₁ : 0 < recip y n+past x n :=
    add_pos_of_pos_of_nonneg (one_div_pos.mpr (hy.iter n).1.1) hp
  have h₂ : 0 < recip z n+past x n :=
    add_pos_of_pos_of_nonneg (one_div_pos.mpr (hz.iter n).1.1) hp
  rw [one_div,one_div,inv_sub_inv h₁.ne' h₂.ne',abs_div,add_sub_add_right_eq_sub,abs_sub_comm (recip z n),
    abs_of_pos (mul_pos h₁ h₂),← reciprocal_gap hy hz ha hb,factor,factor,
    eq_div_iff (mul_pos h₁ h₂).ne']
  ring

/-- Pull an arbitrary set back under a map with a controlled inverse.
No measurable selection of preimages is needed. -/
theorem pull {F : ℝ → ℝ} (hk : 0 ≤ K)
    (h : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ K*|F x-F y|) :
    volume S ≤ ENNReal.ofReal K * volume (F '' S) := by
  have hi : InjOn F S := by
    intro x hx y hy he
    have hh := h x hx y hy
    rw [he,sub_self,abs_zero,mul_zero] at hh
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  conv_lhs => rw [← hi.invFunOn_image Subset.rfl]
  refine Section.length_upper hk ?_
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [hi.leftInvOn_invFunOn hx,hi.leftInvOn_invFunOn hy]
  exact h x hx y hy

def Financed (σ x : ℝ) (n : ℕ) (S : Set ℝ) (L : ℝ) (merged : Prop) :=
  ∀ v ∈ S, ∀ r : ℝ, (∀ z, Prior σ n v z → z ∈ cyl x n →
    (merged → digit z n = digit x n) → r ≤ |v-z|) → r ≤ L

private theorem budget {p : ℝ} (hf : Financed σ x n S L False)
    (ha : ∀ y ∈ S, Point y) (hc : ∀ y ∈ S, y ∈ cyl x n) (hp : 0 < p)
    (h : ∀ y ∈ S, ∃ v ∈ S, ∀ z, Prior σ n v z →
      (recip v n+past x n)*(recip z n+past x n) ≤
        p*|recip v n-recip z n| * (recip y n+past x n)^2) (hy : y ∈ S) :
    1 ≤ p*L*scale x n y^2 := by
  obtain ⟨v,hv,he⟩ := h y hy
  have hu := scale_pos x n (ha _ hy)
  rw [mul_comm p,mul_assoc,← div_le_iff₀ (by positivity)]
  refine hf v hv _ (fun z hz hz' _ => ?_)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (mul_pos (scale_pos x n hz.point) (scale_pos x n hz.other))
  have hi := reciprocal_gap hz.point hz.other (hc _ hv) hz'
  have hh := mul_le_mul_of_nonneg_right (he _ hz) (sq_nonneg (Q x n))
  rw [← hi] at hh
  simp only [factor] at hh ⊢
  linarith only [hh]

/-- A common distortion budget for one digit, with an arbitrary
set of tails. Neither the tails nor their preimage need be measurable. -/
theorem fixed_rate {p m : ℝ} (hf : Financed σ x n S L False) (hl : 0 ≤ L)
    (ha : ∀ y ∈ S, Point y) (hc : ∀ y ∈ S, y ∈ cyl x n) (hd : ∀ y ∈ S, digit y n = d)
    (hp : 0 < p) (hv : p*phase.real (gaussMap^[n+1] '' S) ≤ m)
    (hh : ∀ y ∈ S, ∃ v ∈ S, ∀ z, Prior σ n v z →
      (recip v n+past x n)*(recip z n+past x n) ≤
        p*|recip v n-recip z n| * (recip y n+past x n)^2) :
    volume S ≤ ENNReal.ofReal (m*L) := by
  have ht' (y) (hy : y ∈ S) := budget hf ha hc hp hh hy
  have hu : volume S ≤ ENNReal.ofReal (p*L) * volume (gaussMap^[n+1] '' S) := by
    refine pull (by positivity) (fun y hy z hz => ?_)
    rw [← within_exit (ha _ hy) (ha _ hz) (hc _ hy) (hc _ hz)
      ((hd _ hy).trans (hd _ hz).symm),mul_left_comm]
    apply le_mul_of_one_le_right (abs_nonneg _)
    have h₁ := scale_pos x n (ha _ hy)
    have h₂ := scale_pos x n (ha _ hz)
    rcases le_total (scale x n y) (scale x n z) with h|h
    · exact (ht' y hy).trans (mul_le_mul_of_nonneg_left
        (by rw [sq]; exact mul_le_mul_of_nonneg_left h h₁.le) (by positivity))
    exact (ht' z hz).trans (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul_of_nonneg_right h h₂.le) (by positivity))
  have he : volume (gaussMap^[n+1] '' S) =
      ENNReal.ofReal (phase.real (gaussMap^[n+1] '' S)) := by
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),phase,
      Measure.restrict_apply' measurableSet_Ioo,
      inter_eq_left.mpr (show gaussMap^[n+1] '' S ⊆ Ioo (0:ℝ) 1 from
        image_subset_iff.mpr fun _ h => ((ha _ h).iter _).1)]
  rw [he,← ENNReal.ofReal_mul (by positivity)] at hu
  exact hu.trans (ENNReal.ofReal_le_ofReal (by
    linarith only [mul_le_mul_of_nonneg_right hv hl]))

theorem fixed {r : ℝ} (hr : 0 ≤ r) (hf : Financed σ x n S L False) (hk : 0 < k) (hl : 0 ≤ L)
    (ha : ∀ y ∈ S, Point y) (hc : ∀ y ∈ S, y ∈ cyl x n) (hd : ∀ y ∈ S, digit y n = d)
    (hs : Portion r u k (gaussMap^[n+1] '' S))
    (ht : 10000 ≤ d ∨ Portion r u (k+1) (gaussMap^[n+1] '' S)) :
    volume S ≤ ENNReal.ofReal (1.199*(r*peak k)*L) := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨p,hp,m,hm,he,hv,hh⟩ := allowance σ hr hk (past_range x n).1 h ha hd hs ht
  refine fixed_rate hf hl ha hc hd hp ?_ hh
  have ht' := ENNReal.toReal_le_of_le_ofReal (by have := peak_pos k; positivity) hv
  rw [measureReal_def]
  have hu := mul_le_mul_of_nonneg_left ht' hp.le
  linarith only [hu,mul_le_mul_of_nonneg_right he (mul_nonneg hr (peak_pos k).le)]

end
end Tidal.Spelling
