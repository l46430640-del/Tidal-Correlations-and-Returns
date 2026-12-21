import Tidal.Takeoff.Agree
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set Filter Topology Metric
namespace Tidal.Takeoff
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff ENat
abbrev Point := ℝ × ℝ × ℝ
variable {ν r g θ σ : ℝ} {f : Point → ℝ} {z : Point} {k : ℕ}

def shift (ν : ℝ) (z : Point) (x : ℝ) : Point := (z.1,z.2.1,z.2.2+ν*x)
def row (ν : ℝ) (z : Point) (f : Point → ℝ) (x : ℝ) := f (shift ν z x)
def tangent (ν : ℝ) (f : Point → ℝ) (z : Point) := deriv (row ν z f) 0

@[simp] theorem shift_zero (ν : ℝ) (z : Point) : shift ν z 0 = z := by simp [shift]

theorem shift_add (ν : ℝ) (z : Point) (x y : ℝ) :
    shift ν (shift ν z x) y = shift ν z (x+y) := by simp [shift,mul_add,add_assoc]

theorem deriv_shift (ν : ℝ) (z : Point) :
    HasDerivAt (shift ν z) (0,0,ν) 0 := by
  have ht : HasDerivAt (fun x : ℝ => z.2.2+ν*x) ν 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul ν).const_add z.2.2)
  exact (hasDerivAt_const (0:ℝ) z.1).prodMk ((hasDerivAt_const (0:ℝ) z.2.1).prodMk ht)

theorem deriv_row (ν : ℝ) (z : Point) (f : Point → ℝ) :
    deriv (row ν z f) = row ν z (tangent ν f) := by
  funext x
  have he : row ν (shift ν z x) f = fun y => row ν z f (x+y) :=
    funext fun y => congrArg f (shift_add ν z x y)
  change _ = deriv (row ν (shift ν z x) f) 0
  rw [he,deriv_comp_const_add,add_zero]

theorem iter_row (ν : ℝ) (z : Point) (f : Point → ℝ) (n : ℕ) :
    iteratedDeriv n (row ν z f) = row ν z ((tangent ν)^[n] f) := by
  induction n with
  | zero => rw [iteratedDeriv_zero,Function.iterate_zero_apply]
  | succ n ih => rw [iteratedDeriv_succ,ih,deriv_row,Function.iterate_succ_apply']

theorem tangent_smooth (hf : ContDiffAt ℝ ∞ f z) (ν : ℝ) :
    ContDiffAt ℝ ∞ (tangent ν f) z := by
  have he : tangent ν f =ᶠ[𝓝 z] fun y => fderiv ℝ f y (0,0,ν) := by
    filter_upwards [(hf.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)]
      with y hy
    have hd : DifferentiableAt ℝ f (shift ν y 0) := by
      rw [shift_zero]; exact hy.differentiableAt one_ne_zero
    have h := (hd.hasFDerivAt.comp_hasDerivAt 0 (deriv_shift ν y)).deriv
    rw [shift_zero] at h
    exact h
  exact ((hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffAt_const).congr_of_eventuallyEq he

theorem iter_smooth (hf : ContDiffAt ℝ ∞ f z) (ν : ℝ) (k : ℕ) :
    ContDiffAt ℝ ∞ ((tangent ν)^[k] f) z := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact tangent_smooth ih ν

theorem row_smooth (hf : ContDiffAt ℝ ∞ f z) (ν : ℝ) :
    ContDiffAt ℝ ∞ (row ν z f) 0 := by
  have h : ContDiffAt ℝ ∞ f (shift ν z 0) := by rwa [shift_zero]
  exact h.comp 0 (show ContDiffAt ℝ ∞ (shift ν z) 0 by unfold shift; fun_prop)

end
end Tidal.Takeoff
