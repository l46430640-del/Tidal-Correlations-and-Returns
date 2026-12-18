import Tidal.Streak.Alarm

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy Crossover
open Watch (time Calm)

-- Use the integer clock at a shifted log amplitude.  A tick is zero
-- for nonpositive thresholds; the first two denominators may coincide.
def tick (x t : ℝ) : ℕ := alarm x (exp (-t))

theorem tick_first (x t : ℝ) : First (fun a => t ≤ time x a) (tick x t) := by
  have h := Streak.alarm_first x (exp_pos (-t))
  simpa only [tick,First,Streak.above (exp_pos _),m,log_exp,neg_neg] using h

variable {x y m M K t : ℝ} {n : ℕ}

theorem tick_le (h : t ≤ time x n) : tick x t ≤ n :=
  le_of_not_gt fun e => (tick_first x t).2 _ e h

theorem tick_mono (x : ℝ) : Monotone (tick x) :=
  fun _ v h => tick_le (h.trans (tick_first x v).1)

theorem tick_same (h : Deviation.Agree n x y) (ha : tick x t ≤ n) :
    tick y t = tick x t := by
  have he (i) (hi : i ≤ tick x t) : time x i = time y i := by
    rw [time,time,same_Q (h.mono (hi.trans ha))]
  apply le_antisymm (tick_le (le_trans (tick_first x t).1 (he _ le_rfl).le))
  exact le_of_not_gt fun e => (tick_first x t).2 _ e
    ((tick_first y t).1.trans (he _ e.le).ge)

-- The first admissible index for the sufficient condition, and the
-- index before which even the two rounded inputs can coincide.
def upper (x m M K : ℝ) := tick x (m-M+5*K*log m)
def lower (x m M K : ℝ) := tick x (m-M-K)

/-- Discrepancy index n measured against the scalar precision M.
The two constants bounding increments and locating n may be enlarged
to the same K. -/
structure Clock (x m K : ℝ) (n : ℕ) : Prop where
  positive : 1 ≤ K
  large : 1 ≤ log m
  calm : Calm K x
  at_mark : |time x n-m| ≤ K*log m
  size_bound : log (size n) ≤ 2*log m

/-- Estimates on *every* possible stopping index in the band, using
real subtraction even for the integer offsets. -/
structure Lead (x m M K : ℝ) (n a : ℕ) : Prop where
  early : a < n
  small : log (size a) ≤ 2*log m
  order : M ≤ 2*K*(n-a:ℝ) ∧ (n-a:ℝ) ≤ 4*M
  price : |time x n-time x a-M| ≤ 10*K*log m

variable (c : Clock x m K n) (hM : 32*K*log m ≤ M) (hm : M ≤ m)
include c hM hm

theorem Clock.bracket :
    let i := lower x m M K
    let j := upper x m M K
    2*log m ≤ j ∧ i ≤ j ∧ (j-i:ℝ) ≤ 16*K*log m ∧
      ∀ a ∈ Icc i j, Lead x m M K n a := by
  intro i j
  have hk := c.positive
  have hl := c.large
  have hK : 0 < K := by linarith
  have hb := le_mul_of_one_le_right hK.le hl
  have h₁ := (tick_first x (m-M-K)).1
  have h₂ := tick_first x (m-M+5*K*log m)
  change m-M-K ≤ time x i at h₁
  change First _ j at h₂
  have hij : i ≤ j := tick_mono x (by linarith)
  have hn := abs_le.mp c.at_mark
  have hj : j ≤ n := tick_le (by linarith)
  have mono : Monotone (time x) := fun a b ha =>
    mul_le_mul_of_nonneg_left (log_le_log (Q_pos x a) (Q_mono x ha)) two_pos.le
  have small (a) (ha : a ≤ j) : log (size a) ≤ 2*log m :=
    (log_le_log (size_pos _) (show size a ≤ size n by
      unfold size; gcongr; exact ha.trans hj)).trans c.size_bound
  have h₃ : 2*log m ≤ j := by
    have ht : time x j ≤ K*(j+log 2) := by
      simpa [time,Q,gaussDenoms,size] using c.calm 0 j
    by_contra! he
    linarith only [h₂.1,ht,hm,hb,mul_lt_mul_of_pos_left he hK,
      mul_le_mul_of_nonneg_left Entropy.log_bounds.2 hK.le,hK]
  have hj' : j-1 < j := by
    have : 0 < (j:ℝ) := by linarith
    have := Nat.cast_pos.mp this
    omega
  have h₄ : time x j ≤ m-M+8*K*log m := by
    have ht := c.calm (j-1) 1
    rw [Nat.sub_add_cancel (by omega),Nat.cast_one] at ht
    change time x j-time x (j-1) ≤ _ at ht
    linarith only [ht,lt_of_not_ge (h₂.2 _ hj'),hb,
      mul_le_mul_of_nonneg_left (small _ hj'.le) hK.le]
  refine ⟨h₃,hij,?_,?_⟩
  · have he : time x (j-1) < m-M+5*K*log m := lt_of_not_ge (h₂.2 _ hj')
    rcases hij.eq_or_lt with hi|hi
    · rw [hi]; linarith only [hK,hb]
    have hg := Echo.gain x (show i ≤ j-1 by omega)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hg
    have hi' : (i:ℝ) ≤ j := Nat.cast_le.mpr hij
    linarith only [he,hg,h₁,hK,hb,Entropy.log_bounds.2,hk,
      mul_le_mul_of_nonneg_right Entropy.log_bounds.1 (sub_nonneg.mpr hi')]
  rintro a ⟨ha,hj'⟩
  have h₅ : |time x n-time x a-M| ≤ 10*K*log m := by
    rw [abs_le]
    constructor <;> linarith only [hn.1,hn.2,hb,hK,mono ha,mono hj',h₁,h₄]
  have ha' : a < n := lt_of_not_ge fun e => by
    linarith only [mono e,(abs_le.mp h₅).1,hM,hb,hK]
  refine ⟨ha',small a hj',⟨?_,?_⟩,h₅⟩
  · have ht := c.calm a (n-a)
    rw [Nat.add_sub_of_le ha'.le,Nat.cast_sub ha'.le] at ht
    change time x n-time x a ≤ _ at ht
    linarith only [ht,hM,hK,hb,(abs_le.mp h₅).1,
      mul_le_mul_of_nonneg_left (small a hj') hK.le]
  have hg := Echo.gain x ha'.le
  have he : (a:ℝ) ≤ n := Nat.cast_le.mpr ha'.le
  linarith only [hg,(abs_le.mp h₅).2,hM,hb,hk,Entropy.log_bounds.2,
    mul_le_mul_of_nonneg_right Entropy.log_bounds.1 (sub_nonneg.mpr he)]

end
end Tidal.Alert
