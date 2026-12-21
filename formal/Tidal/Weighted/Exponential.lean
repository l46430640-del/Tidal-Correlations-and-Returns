import Tidal.Weighted.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Filter Topology Metric
namespace Tidal.Weighted
noncomputable section
open scoped NNReal

open Takeoff
open scoped ContDiff ENat
variable {w x A B C : ℝ} {k l i : ℕ} {f g : ℝ → ℝ}
open Real

def expCost : ℕ → ℝ
  | 0 => 2
  | k+1 => 2+2^k*(expCost k+1)

theorem expCost_pos (k : ℕ) : 0 < expCost k := by
  induction k with
  | zero => norm_num [expCost]
  | succ k ih => rw [expCost]; positivity

theorem Control.low (hf : ContDiffAt ℝ ∞ f x) (he : |f x| ≤ A) (w : ℝ) :
    Control w 0 x f A := by
  refine ⟨hf,fun j hj => ?_⟩
  rwa [Nat.eq_zero_of_le_zero hj,zero]

theorem Control.perturb (h : Control w k x f A) (ha : A ≤ 1) :
    Control w k x (fun y => exp (f y)-1) (expCost k*A) := by
  have hs : ContDiffAt ℝ ∞ (fun y => exp (f y)-1) x := h.smooth.exp.sub contDiffAt_const
  have hv := (Real.abs_exp_sub_one_le (h.value.trans ha)).trans
    (mul_le_mul_of_nonneg_left h.value two_pos.le)
  have hn := h.nonneg
  induction k with
  | zero => exact low hs hv _
  | succ k ih =>
    have hp := expCost_pos k
    have he : Control w k x (fun y => exp (f y)) (expCost k+1) := by
      have ht := (ih (h.lower k.le_succ)).add (Control.const 1)
      rw [abs_one] at ht
      have hu : (fun y => exp (f y)-1) + (fun _ => (1:ℝ)) = (fun y => exp (f y)) :=
        funext fun _ => sub_add_cancel ..
      rw [hu] at ht
      exact ht.mono (add_le_add_left (mul_le_of_le_one_right hp.le ha) _)
    rw [expCost,add_mul]
    refine Control.up hs (hv.trans (le_add_of_nonneg_right (by positivity))) ?_
    rw [mul_assoc ((2:ℝ)^k)]
    apply ((he.mul h.down).mono (le_add_of_nonneg_left (by positivity))).cong
    filter_upwards [(grade h.smooth 1).eventually (by simp)] with y hy
    simp only [D,deriv_sub_const,deriv_exp (hy.differentiableAt (by simp)),Pi.mul_apply]
    ring

theorem Control.exponential {b : ℝ}
    (h : Control w k x (fun y => f y-b) A) (ha : A ≤ 1) :
    Control w k x (fun y => exp (f y)-exp b) (exp b*(expCost k*A)) := by
  have he := (h.perturb ha).scale (exp b)
  have ht : (fun y => exp b*(exp (f y-b)-1)) = (fun y => exp (f y)-exp b) := by
    funext y; rw [mul_sub,mul_one,← exp_add,add_sub_cancel]
  rwa [ht,abs_of_pos (exp_pos _)] at he

end
end Tidal.Weighted
