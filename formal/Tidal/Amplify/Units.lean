import Tidal.Weighted.Transport
import Tidal.Exposure.Pointwise

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Amplify
noncomputable section
open scoped NNReal

open Weighted Real
open scoped ContDiff ENat
variable {U Z J C E w x : ℝ} {k : ℕ} {f g p q : ℝ → ℝ}

def factor (k : ℕ) (C : ℝ) := 2^k * (expCost k+1) * (C+1)
def unitCost (k : ℕ) (C U Z J E : ℝ) := factor k C * (Exposure.coeff U Z J * E)
def total (k : ℕ) (C : ℝ) := (C+24)*factor k C

structure Input (C U Z J E : ℝ) : Prop where
  large : 1 ≤ C
  waves : 0 ≤ U
  twist : 0 ≤ Z
  gradient : 0 ≤ J
  err : 0 ≤ E
  small : E ≤ 1

theorem total_pos (k : ℕ) (hC : 1 ≤ C) : 0 < total k C := by
  have := expCost_pos k
  unfold total factor; positivity

namespace Input
variable (h : Input C U Z J E)
include h

theorem cost : 1 ≤ Exposure.coeff U Z J :=
  le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right h.waves) (le_add_of_nonneg_right h.twist))
    (mul_nonneg h.waves h.gradient)

theorem waves_le : (1+U)*(1+Z) ≤ Exposure.coeff U Z J :=
  le_add_of_nonneg_right (mul_nonneg h.waves h.gradient)

theorem grad_le : U*(1+J) ≤ Exposure.coeff U Z J := by
  unfold Exposure.coeff
  nlinarith only [h.waves,h.twist,mul_nonneg h.waves h.twist]

theorem control (k : ℕ) :
    2^k*((expCost k+1)*E*((C+1)*((1+U)*(1+Z)))) ≤ unitCost k C U Z J E := by
  have := h.large
  have := h.err
  have := expCost_pos k
  calc
    _ ≤ 2^k*((expCost k+1)*E*((C+1)*Exposure.coeff U Z J)) := by
      gcongr; exact h.waves_le
    _ = _ := by unfold unitCost factor; ring

theorem linear (k : ℕ) : E ≤ unitCost k C U Z J E := by
  have hu : 1 ≤ factor k C :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (le_add_of_nonneg_left (expCost_pos k).le))
      (le_add_of_nonneg_left (zero_le_one.trans h.large))
  exact (le_mul_of_one_le_left h.err h.cost).trans
    (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans h.cost) h.err) hu)

theorem nonneg (k : ℕ) : 0 ≤ unitCost k C U Z J E := h.err.trans (h.linear k)

theorem quadratic (k : ℕ) :
    2^k*(E*((C+1)*(1+U))) ≤ unitCost k C U Z J E := by
  have := h.large
  have := h.waves
  have := h.err
  have := expCost_pos k
  refine le_trans ?_ (h.control k)
  gcongr
  · exact le_mul_of_one_le_left h.err (le_add_of_nonneg_left (expCost_pos k).le)
  · exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right h.twist)

theorem mixed {d : ℝ} (hd : 0 ≤ d) (hz : d ≤ Z) (k : ℕ) :
    2^k*(d*(expCost k*E)*((C+1)*(1+U))) ≤ unitCost k C U Z J E ∧
    2^k*(d*E) ≤ unitCost k C U Z J E := by
  have hc := h.large
  have hu := h.waves
  have he := h.err
  have hx := expCost_pos k
  have := h.twist
  have ht : d ≤ 1+Z := hz.trans (le_add_of_nonneg_left zero_le_one)
  constructor
  · rw [show d*(expCost k*E)*((C+1)*(1+U)) =
        expCost k*E*((C+1)*((1+U)*d)) by ring]
    refine le_trans ?_ (h.control k)
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  · rw [mul_comm d E]
    refine le_trans ?_ (h.control k)
    have hs : d ≤ (C+1)*((1+U)*(1+Z)) :=
      ht.trans ((le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hu)).trans
        (le_mul_of_one_le_left (by have := h.twist; positivity)
          (le_add_of_nonneg_left (by positivity))))
    gcongr
    exact le_mul_of_one_le_left he (le_add_of_nonneg_left hx.le)

end Input

end
end Tidal.Amplify
