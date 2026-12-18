import Tidal.Resolution.Records

open Set Filter Topology Real
namespace Tidal.Resolution
noncomputable section
open BianchiIX Entropy MeasureTheory
open Letter (bits)
open scoped Classical

/-- A harmless shift keeps both logarithms positive, including at zero. -/
def count (n : ℕ) : ℝ := (↑(n+4) : ℝ)

theorem count_gt (n : ℕ) : 1 < count n := by
  unfold count
  exact_mod_cast show 1 < n+4 by omega

theorem log_count (n : ℕ) : 1 < log (count n) := by
  have h : (2:ℝ)^2 ≤ count n := by
    unfold count
    exact_mod_cast show 2^2 ≤ n+4 by omega
  have hl := log_le_log (by norm_num) h
  rw [log_pow] at hl
  norm_num at hl
  linarith only [hl,log_two_gt_d9]

def gauge (p : ℝ) (n : ℕ) : ℝ :=
  (count n * log (count n) ^ (p/2))⁻¹

theorem gauge_scale {p : ℝ} (hp : 0 < p) : Scale (gauge p) := by
  intro n
  have h := one_le_mul_of_one_le_of_one_le (count_gt n).le
    (one_le_rpow (log_count n).le (half_pos hp).le)
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le h),inv_le_one_of_one_le₀ h⟩

theorem gauge_sum {p : ℝ} (hp : 0 < p) : Summable (gauge p) ↔ 2 < p := by
  let f : ℕ → ℝ := fun n => ((n:ℝ) * log n ^ (p/2))⁻¹
  have hh := half_pos hp
  have h₁ : 0 ≤ᶠ[atTop] f := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have ht := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    change 0 ≤ ((n:ℝ) * log n ^ (p/2))⁻¹
    positivity
  have h₂ : ∀ᶠ n in atTop, f (n+1) ≤ f n := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have ht := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    have hb : (n:ℝ) ≤ ↑(n+1) := by simp
    have hn' : 0 < (n:ℝ) := by exact_mod_cast show 0 < n by omega
    exact inv_anti₀ (mul_pos hn' (rpow_pos_of_pos ht _))
      (mul_le_mul hb (rpow_le_rpow ht.le (log_le_log hn' hb) hh.le)
        (by positivity) (by positivity))
  have h₃ : (fun n : ℕ => 2^n * f (2^n)) =
      fun n : ℕ => (log 2 ^ (p/2))⁻¹ * ((n:ℝ)^(p/2))⁻¹ := by
    funext n
    dsimp [f]
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,mul_rpow (Nat.cast_nonneg _)
      (log_pos (by norm_num : (1:ℝ)<2)).le,mul_inv,mul_inv_cancel_left₀ (by positivity),
      mul_inv_rev]
  change (Summable fun n : ℕ => f (n+4)) ↔ _
  have ht : 0 < log 2 := log_pos (by norm_num)
  rw [summable_nat_add_iff,← summable_condensed_iff_of_eventually_nonneg h₁ h₂,h₃,
    summable_mul_left_iff (by positivity),summable_nat_rpow_inv]
  constructor <;> intro <;> linarith

variable {E : Set ℝ} {x : ℝ} {q : ℕ → ℝ} {U : ℕ → Bool} {L : ℕ → ℕ}
    {V : E → ℕ → Bool} {P : E → ℕ → ℕ}

/-- The excess over the clock and its first logarithmic correction. -/
def excess (q : ℕ → ℝ) (x y : ℝ) (n : ℕ) :=
  log (1/|x-y|) - 2*log (q n) - 2*log (count n)

theorem excess_eq {y : ℝ} (n : ℕ) (p b : ℝ) (hq : 0 < q n) (hy : x ≠ y) :
    excess q x y n - (p*log (log (count n)) + b) =
    log (exp (-b)*(gauge p n)^2) - log (q n ^ 2 * |x-y|) := by
  have h₁ := zero_lt_one.trans (count_gt n)
  have h₂ := zero_lt_one.trans (log_count n)
  have h₃ := abs_pos.mpr (sub_ne_zero.mpr hy)
  unfold excess gauge
  rw [one_div,log_inv,log_mul (by positivity) (by positivity),log_exp,log_pow,log_inv,
    log_mul h₁.ne' (by positivity),log_rpow h₂,log_mul (by positivity) h₃.ne',log_pow]
  norm_num
  ring

/-- The upper inequality holds simultaneously for all partners whose earlier
lengths agree, no matter what happens after the indicated discrepancy.
At the critical coefficient even an arbitrary additive allowance fails,
with just one passage inserted or removed. -/
structure Edge (E : Set ℝ) (x : ℝ) (q : ℕ → ℝ)
    (U : ℕ → Bool) (L : ℕ → ℕ) (V : E → ℕ → Bool) (P : E → ℕ → ℕ) : Prop where
  upper : ∀ p > (2:ℝ), ∀ b : ℝ, ∀ᶠ n in atTop, ∀ y : E, (∀ i < n, L i = P y i) →
    (U n ≠ V y n ∨ L n ≠ P y n) → excess q x y n < p*log (log (count n)) + b
  lower : ∀ b : ℝ, ∀ δ > 0, ∃ᶠ n in atTop, ∃ y : E, (y:ℝ)-x ∈ Ioo 0 δ ∧
    2*log (log (count n)) + b < excess q x y n ∧ Echo.Trace n 0 U (V y) L (P y)

theorem edge_of_tests (hq : ∀ n, 0 < q n)
    (ht : ∀ p : ℚ, (2:ℝ) ≤ p → Sharp E (gauge p) x q U L V P) :
    Edge E x q U L V P := by
  constructor
  · intro p hp b
    obtain ⟨z,hz,hp'⟩ := exists_rat_btwn hp
    have hp₀ : 0 < (z:ℝ) := by linarith
    have hs := (ht z hz.le).converges.mp ((gauge_sum hp₀).mpr hz)
    filter_upwards [hs (exp (-b))] with n hn y hprev hdiff
    have hpos := (gauge_scale hp₀ n).1
    have hl := hn y hprev hdiff
    have hxy : x ≠ (y:ℝ) := by
      intro e
      rw [e,sub_self,abs_zero,mul_zero] at hl
      exact hl.not_ge (by positivity)
    have H := log_lt_log (by positivity) hl
    have ha := mul_lt_mul_of_pos_right hp' (log_pos (log_count n))
    linarith only [excess_eq n z b (hq n) hxy,H,ha]
  intro b δ hδ
  have ht' : Sharp E (gauge 2) x q U L V P := by
    simpa using ht 2 (by norm_num)
  have hsum : ¬Summable (gauge 2) := by rw [gauge_sum (by norm_num)]; simp
  apply ((ht'.diverges.mp hsum) (exp (-b)) (exp_pos _) _ hδ).mono
  rintro n ⟨y,hy,hl,_,_,hw⟩
  have hxy := (sub_pos.mp hy.1).ne
  have ha := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hb := hq n
  have H := log_lt_log (by positivity) hl
  exact ⟨y,hy,by linarith only [excess_eq n 2 b hb hxy,H],hw⟩

theorem edge {f : ℝ → ℝ} (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f) :
    ∀ᵐ x ∂volume.restrict E, Edge E x (Q (f x)) (bits (f x)) (digit (f x))
      (fun y => bits (f y)) (fun y => digit (f y)) := by
  have ha : ∀ᵐ x ∂volume.restrict E, ∀ p : ℚ, (2:ℝ) ≤ p →
      Sharp E (gauge p) x (Q (f x)) (bits (f x)) (digit (f x))
        (fun y => bits (f y)) (fun y => digit (f y)) := by
    rw [ae_all_iff]
    intro p
    by_cases hp : (2:ℝ) ≤ p
    · filter_upwards [sharp h he hf (gauge_scale (show 0 < (p:ℝ) by linarith))] with x hx _
      exact hx
    exact Eventually.of_forall (fun _ hh => (hp hh).elim)
  exact ha.mono fun x hx => edge_of_tests (Q_pos _) hx

end
end Tidal.Resolution
