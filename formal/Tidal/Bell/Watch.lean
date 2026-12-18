import Tidal.Assembly.Prompt
import Tidal.Sensor.Reading
import Tidal.Bell.Clock

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter
open Alert (Rounded)
open Budget (joint)
open Echo (splitAt)

variable {A C d B η ε x y r s M Z : ℝ} {a w J : ℕ} {z : ℕ × ℕ}

/-- The instrument need only guarantee these intervals from a fixed
round on. A floor on the radius accounts for the matrix error. -/
def scale (a : ℕ) (M : ℝ) := min M (3*log (Resolution.count a))

def Reliable (A C d B η : ℝ) (J : ℕ) :=
  ∀ a ≥ J, ∀ x M r, Rounded A C d B η x M a r →
    |r-gaussMap^[a] x| ≤ 4*exp (-scale a M)

theorem accurate (A C : ℝ) (hd : 0 < d) (hη : 0 < η) (B : ℝ) {p : ℕ} (hp : 0 < p) :
    ∃ J, ∀ a ≥ J, ∀ x r, Alert.Value A C d B η x a r →
      |r-gaussMap^[a] x| ≤ 1/Resolution.count a^p := by
  obtain ⟨K,_,n,h⟩ := Sensor.accurate A C hd (by positivity : (0:ℝ) < 2*p) 0
  obtain ⟨j,hj⟩ := Sensor.budget (K := K) hη B
  refine ⟨max 4 (max j n),?_⟩
  rintro a ha x r ⟨g,b,N,⟨hb,ht⟩,⟨τ,hτ,f,he⟩,rfl⟩
  have hv := (h hb ht a (by omega) τ hτ f N (he.trans (hj b a (by omega) τ hτ))
    (Dial.q N-1) (by rw [sub_self,abs_zero]; positivity)).2.1
  have hm : Resolution.count a ≤ (Sensor.epoch b τ)^2 := by
    have h₀ := Sensor.was_later (k := a-1) (by omega) hτ
    unfold Resolution.count
    rw [Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one] at h₀
    rw [Nat.cast_add,Nat.cast_ofNat]
    have h' : (4:ℝ) ≤ a := by exact_mod_cast (show 4 ≤ a by omega)
    nlinarith [sq_nonneg (Sensor.epoch b τ-3)]
  have h₀ := zero_lt_one.trans (Resolution.count_gt a)
  have hl := log_le_log h₀ hm
  rw [log_pow,Nat.cast_ofNat] at hl
  rw [one_div,← exp_log (pow_pos h₀ p),← exp_neg,log_pow]
  have he' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) p)
  exact hv.trans (exp_le_exp.mpr (by linarith only [he']))

theorem reliable (A C : ℝ) (hd : 0 < d) (hη : 0 < η) (B : ℝ) :
    ∃ J, Reliable A C d B η J := by
  obtain ⟨J,h⟩ := accurate A C hd hη B (by decide : 0 < 3)
  refine ⟨J,?_⟩
  rintro a ha x M r ⟨s,hs,hr⟩
  have hv := h a ha x s hs
  have h₀ := zero_lt_one.trans (Resolution.count_gt a)
  rw [one_div,← exp_log (pow_pos h₀ 3),← exp_neg,log_pow,Nat.cast_ofNat] at hv
  have h₁ := hr.trans (exp_le_exp.mpr (neg_le_neg (show scale a M ≤ M from min_le_left ..)))
  have h₂ := hv.trans (exp_le_exp.mpr (neg_le_neg (show scale a M ≤ 3*log (Resolution.count a)
    from min_le_right ..)))
  linarith only [abs_sub_le r s (gaussMap^[a] x),h₁,h₂,exp_pos (-scale a M)]

/-- Only the round, the precision and the current pair enter.
There is no prescribed warning, rate, amplitude or error frequency. -/
def read (J a : ℕ) (M r s : ℝ) :=
  if J ≤ a then Alert.report a (scale a M) r s else none

/-- No false dates, even if one of the records never splits. -/
theorem Reliable.sound (h : Reliable A C d B η J)
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s)
    (he : ∀ t < a, Alert.row x t = Alert.row y t) (hz : read J a M r s = some z) :
    Alert.split Prod.fst x y z.1 ∧ Alert.split Prod.snd x y z.2 := by
  unfold read at hz
  split at hz
  next ha => exact Alert.true_dates hz (h a ha _ _ _ hr) (h a ha _ _ _ hs) he
  cases hz

/-- Keep just the certified pair with the desired lead. -/
abbrev Detector := ℕ → ℝ → ℝ → Option (ℕ × ℕ)

def watch (w J : ℕ) (price : ℕ → ℝ) : Detector := fun a r s =>
  if J ≤ a then Online.inspect a w (scale a (price a)) r s else none

theorem Reliable.quiet (h : Reliable A C d B η J) {price : ℕ → ℝ}
    (hb : Alert.split Prod.fst x y (gap x y))
    (hd : Alert.split Prod.snd x y (splitAt x y))
    (ha : a+w < joint x y)
    (hr : Rounded A C d B η x (price a) a r)
    (hs : Rounded A C d B η y (price a) a s) :
    watch w J price a r s = none := by
  unfold watch
  split
  next hi =>
    exact Online.silent ha (h a hi _ _ _ hr) (h a hi _ _ _ hs)
      (Alert.matching hb hd ((Nat.le_add_right ..).trans ha.le))
  rfl

end
end Tidal.Bell
