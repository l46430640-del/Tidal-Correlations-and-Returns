import Tidal.Crossover.Suffix

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

variable {N a : ℕ}

def weight (a n : ℕ) := ((n-a:ℕ):ℝ)/n

theorem weight_ge (a n : ℕ) : 0 ≤ weight a n := by unfold weight; positivity

theorem weight_le (a n : ℕ) : weight a n ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.sub_le ..)) (Nat.cast_nonneg _)

theorem weight_ramp (a : ℕ) (hn : 0 < N) : weight a N = 2*ramp a N := by
  have hp : 0 < (N:ℝ) := by positivity
  rw [weight,ramp,mul_div_cancel₀ _ two_ne_zero]
  rcases le_total a N with h|h
  · rw [max_eq_left (sub_nonneg.mpr ((div_le_one hp).mpr (Nat.cast_le.mpr h))),
      Nat.cast_sub h,sub_div,div_self hp.ne']
  rw [max_eq_right (sub_nonpos.mpr ((one_le_div hp).mpr (Nat.cast_le.mpr h))),
    Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]

theorem weight_diff {m : ℕ} (a : ℕ) (hm : m ≤ N) :
    |weight a m-weight a N| ≤ ((N:ℝ)-m)/N := by
  rcases Nat.eq_zero_or_pos m with rfl|h
  · rcases Nat.eq_zero_or_pos N with rfl|hn
    · simp
    simp only [Nat.cast_zero,sub_zero,div_self (show (N:ℝ) ≠ 0 by positivity),
      show weight a 0 = 0 by simp [weight],zero_sub,abs_neg,abs_of_nonneg (weight_ge ..)]
    exact weight_le ..
  have hp : 0 < (m:ℝ) := by positivity
  have hq : 0 < (N:ℝ) := hp.trans_le (Nat.cast_le.mpr hm)
  have he : weight a m ≤ weight a N := by
    rw [weight_ramp _ h,weight_ramp _ (h.trans_le hm),ramp,ramp]
    gcongr
  rw [abs_of_nonpos (sub_nonpos.mpr he),neg_sub,sub_le_iff_le_add,weight,weight]
  have h₁ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (m-a)) hp (Nat.cast_le.mpr hm)
  apply le_trans _ (add_le_add le_rfl h₁)
  rw [← add_div,← Nat.cast_sub hm,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hq.le

/-- A word consists of r consecutive pairs, each containing one
era length and one bit from each record. -/
abbrev Word (r : ℕ) := Fin r → (ℕ × Bool) × (ℕ × Bool)

variable {r : ℕ} {F : Word r → ℝ}

def payoff (u : Trial) (F : Word r → ℝ) := meanOn r (record r) u F

def prior (u : Trial) (a : ℕ) (F : Word r → ℝ) :=
  (∑ i ∈ Finset.range (min a (u.starts r)), F (labels u (record r) i))/u.starts r

def product (F : Word r → ℝ) := ∫ p, F (readout (record r) p) ∂invariant

theorem payoff_bound (u : Trial) (hf : ∀ w, |F w| ≤ 1) : |payoff u F| ≤ 1 := by
  rw [payoff,meanOn,abs_div,abs_of_nonneg (show 0 ≤ (u.starts r:ℝ) from Nat.cast_nonneg _)]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hf _).trans_eq (by simp))

theorem product_bound (hf : ∀ w, |F w| ≤ 1) : |product F| ≤ 1 := by
  rw [← Real.norm_eq_abs,product]
  simpa using norm_integral_le_of_norm_le_const
    (μ := invariant) (f := fun p => F (readout (record r) p))
    (C := 1) (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hf _)

theorem payoff_split (u : Trial) (a : ℕ) (F : Word r → ℝ) :
    payoff u F-prior u a F = weight a (u.starts r)*payoff (suffix u a) F := by
  rcases le_or_gt (u.starts r) a with h|h
  · simp [payoff,meanOn,prior,min_eq_right h,weight,Nat.sub_eq_zero_of_le h]
  have hn : a ≤ u.s.card := h.le.trans (Nat.sub_le ..)
  have hp : (↑(u.starts r-a):ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)).ne'
  rw [payoff,meanOn,prior,min_eq_left h.le,← sub_div,payoff,meanOn,
    suffix_starts,weight,mul_comm,div_mul_div_cancel₀ hp]
  simp only [suffix_labels u hn]
  congr 1
  rw [sub_eq_iff_eq_add',← Finset.sum_range_add, Nat.add_sub_of_le h.le]

theorem starts_loss {r a : ℕ} {δ : ℝ} (u : Trial) (ha : a ≤ u.N) (hd : 0 < δ)
    (hr : r ≤ δ*a) (hh : u.holes ≤ δ*u.N) :
    (u.N:ℝ)-u.starts r ≤ 2*δ*u.N := by
  have hm : (u.s.card:ℝ) ≤ (u.starts r:ℝ)+r := by
    unfold Trial.starts
    exact_mod_cast (show u.s.card ≤ u.s.card-(r-1)+r by omega)
  rw [Trial.holes] at hh
  linarith only [hh,hm,hr,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hd.le]

variable {δ p q : ℝ}

/-- The final weight is fixed by the original record length.
Passing to complete surviving blocks only changes it by the
discarded fraction. -/
theorem corrected_weight {m : ℕ} (hm : m ≤ N) (hn : 0 < N)
    (hd : 0 < δ) (hl : (N:ℝ)-m ≤ 2*δ*N)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (hf : δ*N ≤ (N-a:ℕ) → |p-q| ≤ δ) :
    |weight a m*p - weight a N*q| ≤ 4*δ := by
  have hN : 0 < (N:ℝ) := by positivity
  have hw := weight_ge a N
  have hx := (weight_diff a hm).trans ((div_le_iff₀ hN).mpr hl)
  have hy : weight a N*|p-q| ≤ 2*δ := by
    rcases le_total (δ*N) (↑(N-a):ℝ) with h|h
    · exact (mul_le_mul (weight_le a N) (hf h) (abs_nonneg _) zero_le_one).trans
        (by linarith)
    have hu : weight a N ≤ δ := (div_le_iff₀ hN).mpr h
    exact (mul_le_mul hu ((abs_sub ..).trans (add_le_add hp hq)) (abs_nonneg _) hd.le).trans_eq
      (by ring)
  refine (abs_sub_le _ (weight a N*p) _).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hw]
  exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hp |>.trans hx) hy).trans_eq (by ring)

end
end Tidal.Crossover
