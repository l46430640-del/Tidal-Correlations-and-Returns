import Tidal.Weighted.Exponential

open Set Filter Topology Metric
namespace Tidal.Weighted
noncomputable section
open scoped NNReal

open Takeoff
open scoped ContDiff ENat
variable {w x A B C : ℝ} {k l i : ℕ} {f g : ℝ → ℝ}

/-- Once the value of the speed is frozen, the top derivative on
the transported error drops out of the Leibniz sum. -/
theorem Control.vanish (hf : Control w k x f A) (hg : Control w k x g B)
    (hw : 0 < w) (hz : f x = 0) :
    Control w k x (f * deriv g) (2^k*(A*(B/w))) := by
  have hd : ContDiffAt ℝ ∞ (deriv g) x := hg.smooth.derivWithin (by simp)
  refine ⟨hf.smooth.mul hd,fun i hi => ?_⟩
  rw [jet_mul hf.smooth hd]
  have ha := hf.nonneg
  have hb := hg.nonneg
  apply sum_control hi (by positivity)
  intro j hj
  by_cases hs : j = 0
  · subst j
    rw [zero,hz,mul_zero,zero_mul,abs_zero]
    positivity
  have hu := (hg.lower (show i-j+1 ≤ k by omega)).derivative hw
  simp only [abs_mul,Nat.abs_cast,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.bounds _ (hj.trans hi))
    (hu.bounds _ le_rfl) (abs_nonneg _) ha) (by positivity)

theorem Control.freeze {v : ℝ} (hf : Control w k x (fun y => f y-v) A)
    (hg : Control w k x g B) (hw : 0 < w) :
    Control w k x (fun y => (f y-f x)*deriv g y) (2^k*((A+A)*(B/w))) := by
  have he := hf.sub ((Control.const _).mono hf.value)
  have hh : (fun y => f y-v) - (fun _ => f x-v) = (fun y => f y-f x) :=
    funext fun _ => sub_sub_sub_cancel_right ..
  rw [hh] at he
  exact he.vanish hg hw (sub_self _)

theorem Control.transport {h : ℝ → ℝ} {v : ℝ}
    (hf : Control w k x (fun y => f y-v) A) (hg : Control w k x g B)
    (hd : Control w k x (fun y => v*deriv h y) C) (hw : 0 < w)
    {p : ℝ → ℝ} (hp : Control w k x p A)
    (he : ∀ y, f y-v = p y*v) :
    Control w k x (fun y => f y*deriv g y - f x*deriv g y + (f y-v)*deriv h y)
      (2^k*((A+A)*(B/w))+2^k*(A*C)) := by
  apply ((hf.freeze hg hw).add (hp.mul hd)).cong
  filter_upwards with y
  simp only [Pi.add_apply,Pi.mul_apply,he]
  ring

theorem Control.resize {a : ℝ} (h : Control w k x f A) (hw : 0 < w) (ha : |a| ≤ w) :
    Control a k x f A := by
  refine ⟨h.smooth,fun j hj => ?_⟩
  have he := h.bounds j hj
  rw [jet,abs_mul,abs_pow,abs_of_pos hw] at he
  rw [jet,abs_mul,abs_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha j) (abs_nonneg _)).trans he

theorem Control.release {C : ℝ} (h : Control w k x f A)
    (hw : 0 < w) (hu : w ≤ 1) (ht : A ≤ w^k*C) :
    Control 1 k x f C := by
  have hn : 0 ≤ C := nonneg_of_mul_nonneg_right (h.nonneg.trans ht) (by positivity)
  refine ⟨h.smooth,fun j hj => ?_⟩
  have he := (h.bounds j hj).trans ht
  rw [jet,abs_mul,abs_of_pos (pow_pos hw _)] at he
  rw [one]
  apply le_of_mul_le_mul_left _ (pow_pos hw j)
  exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hw.le hu hj) hn)

end
end Tidal.Weighted
