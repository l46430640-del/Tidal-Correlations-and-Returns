import Tidal.Waiting.Bound
import Tidal.Trim.Tail
import Tidal.Deviation.Matching

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Waiting
noncomputable section
open scoped NNReal

open BianchiIX Real Entropy Deviation
open scoped ENNReal
variable {x : ℝ} {k n a m : ℕ}

theorem size (x : ℝ) (k : ℕ) : mass (word x k) = len x k := by
  change (phase (cyl x k)).toReal = _
  rw [Trim.phase_length,ENNReal.toReal_ofReal (len_pos _ _).le]

theorem positive (w : GaussWords k) : 0 < mass w := by
  obtain ⟨a,ha⟩ := exists_digitPrefix w.val w.property.2
  rw [w.property.1] at ha
  have he : word (gaussCode a) k = w := by
    apply Subtype.ext
    rw [word,digits_code]
    exact ha
  rw [← he,size]
  exact len_pos ..

def trials (w : GaussWords k) (n : ℕ) := ⌊4*log n/mass w⌋₊+1

theorem square (w : GaussWords k) (hn : 1 ≤ n) :
    phase (misses w a (trials w n)) ≤ ENNReal.ofReal (1/(n:ℝ)^2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 4*log n < (trials w n:ℝ)*mass w := by
    rw [← div_lt_iff₀ (positive w),trials,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ((bound w a (trials w n)).trans ?_)
  calc
    _ ≤ exp (-(2*log n)) := exp_le_exp.mpr (by linarith only [hd])
    _ = _ := by rw [exp_neg,two_mul,exp_add,exp_log hp,one_div,pow_two]

/-- The target word, its length and the date of the first trial may all vary. -/
theorem moving (k a : ℕ → ℕ) (w : ∀ n, GaussWords (k n)) :
    ∀ᵐ x ∂phase, ∀ᶠ n : ℕ in atTop, ∃ i : ℕ, (i:ℝ) ≤ 4*log n/mass (w n) ∧
      word (gaussMap^[a n+i*k n] x) (k n) = w n := by
  have hb := bc (μ := phase) (E := fun n => misses (w n) (a n) (trials (w n) n))
    (summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    ((eventually_ge_atTop 1).mono fun n hn => square (w n) hn)
  filter_upwards [point_ae,hb] with x hx hh
  filter_upwards [hh,eventually_ge_atTop 1] with n h hn
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  by_contra! hc
  exact h ⟨hx,fun i hi => hc i
    (le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ hi))
      (Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (log_nonneg hp)) (positive _).le)))⟩

end
end Tidal.Waiting
