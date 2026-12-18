import Tidal.Echo.Rule
import Tidal.Watch.Twos
import Tidal.Watch.Contrast

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Watch (time)

/-- Twice the logarithm of the growing eigenvalue on the branch 2. -/
def rate : ℝ := 2*log (1+√2)

theorem rate_pos : 0 < rate :=
  mul_pos zero_lt_two (log_pos (lt_add_of_pos_right _ (by positivity)))

def weight (x : ℝ) (k : ℕ) := gaussDenom (digits x) k median

theorem weight_pos (x : ℝ) (k : ℕ) : 0 < weight x k :=
  gaussDenom_pos _ _ Fluctuation.mark.1.le

theorem weight_bounds (x : ℝ) (k : ℕ) :
    time x k ≤ 2*log (weight x k) ∧ 2*log (weight x k) ≤ time x k+2*log 2 := by
  obtain ⟨_,hn,he⟩ := gaussDenoms_bounds (digits x) k
  have h₀ : Q x k ≤ weight x k := le_add_of_nonneg_right (mul_nonneg hn Fluctuation.mark.1.le)
  have h₁ : weight x k ≤ Q x k*2 := by
    unfold Q weight gaussDenom
    linarith only [he,mul_le_of_le_one_right hn Fluctuation.mark.2.1.le]
  have hl := log_le_log (weight_pos ..) h₁
  rw [log_mul (Q_pos ..).ne' two_ne_zero] at hl
  unfold time
  constructor <;> linarith only [hl,log_le_log (Q_pos ..) h₀]

variable {x y : ℝ} {i j k : ℕ}

theorem weight_step (hx : Point x) (ht : digit x k = 2) :
    weight x (k+1) = weight x k * (1+√2) := by
  unfold weight
  rw [gaussDenom_succ _ _ Fluctuation.mark.1.le,hx.nat_digit,ht,Nat.cast_ofNat,
    gaussInv,← Fluctuation.mark.2.2,one_div_one_div]
  congr 1
  rw [Fluctuation.mark.2.2,median]
  ring

theorem linear (hx : Point x) (hi : i ≤ j)
    (ht : ∀ k, i ≤ k → k < j → digit x k = 2) :
    2*log (weight x j)-2*log (weight x i) = rate * (j-(i:ℝ)) := by
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have he := ih fun k hk hl => ht k hk (hl.trans j.lt_succ_self)
    rw [weight_step hx (ht j hj j.lt_succ_self),log_mul (weight_pos ..).ne' (by positivity),
      Nat.cast_add,Nat.cast_one]
    unfold rate at *
    linarith only [he]

theorem timing (hx : Point x) (hi : i ≤ j)
    (ht : ∀ k, i ≤ k → k < j → digit x k = 2) :
    |time x j-time x i-rate*(j-(i:ℝ))| ≤ 2*log 2 := by
  rw [← linear hx hi ht,abs_le]
  constructor <;> linarith only [(weight_bounds x i).1,(weight_bounds x i).2,
    (weight_bounds x j).1,(weight_bounds x j).2]

theorem matching (hx : Point x) (hy : Point y) (ha : Agree j x y)
    (hi : i < j) : digit x i = digit y i := by
  rw [← hx.nat_digit,← hy.nat_digit,ha i hi]

theorem anchor (hx : Point x) (hy : Point y) (ha : Agree (i+1) x y)
    (hd : digit x i ≠ 2) (ht : bits x (i+1) ≠ bits y (i+1)) :
    First (differs x y) (i+1) := by
  refine ⟨ht,?_⟩
  have he : y ∈ cyl x (i+1) := by rw [cyl,same_word.mp ha]; exact hy.mem _
  exact fun n hn hh => hd (Watch.locked hx he hh (Nat.le_of_lt_succ hn) (Nat.lt_succ_self i))

theorem twin (hx : Point x) (hy : Point y) (ha : Agree j x y)
    (hd : bits x i ≠ bits y i) :
    ∀ k, i ≤ k → k < j → digit x k = 2 := by
  have he : y ∈ cyl x j := by rw [cyl,same_word.mp ha]; exact hy.mem _
  exact fun _ hk hk' => Watch.locked hx he hd hk hk'

def Run (U V : ℕ → Bool) (D H : ℕ → ℕ) (i j : ℕ) :=
  (∀ k ∈ Icc i j, U k ≠ V k) ∧
  ∀ k ∈ Ico i j, D k = 2 ∧ H k = 2 ∧ U (k+1) = !U k ∧ V (k+1) = !V k

theorem run (hx : Base x) (hy : Base y) (ha : Agree j x y)
    (hd : bits x i ≠ bits y i) : Run (bits x) (bits y) (digit x) (digit y) i j := by
  constructor
  · intro k hk
    obtain ⟨hk,hk'⟩ := hk
    induction k,hk using Nat.le_induction with
    | base => exact hd
    | succ k _ ih =>
      have he := matching hx.typical.1 hy.typical.1 ha (show k < j by omega)
      exact ((Echo.propagation hx hy he).mp (ih (by omega))).2
  intro k hk
  have h₁ := twin hx.typical.1 hy.typical.1 ha hd k hk.1 hk.2
  have h₂ := (matching hx.typical.1 hy.typical.1 ha hk.2).symm.trans h₁
  refine ⟨h₁,h₂,?_,?_⟩
  · rw [Echo.rule hx k,h₁]
    simp [Echo.letter]
  rw [Echo.rule hy k,h₂]
  simp [Echo.letter]

end
end Tidal.Streak
