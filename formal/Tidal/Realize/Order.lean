import Tidal.Realize.Smooth
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Realize
noncomputable section
open scoped NNReal

open Bounds Strip Jets Singular
variable {α : Type*} {s : Scale α} {A : α → ℝ} {m k : ℕ} {δ G : ℝ}
variable {d : α → Vector m}
variable {u : α × ℝ → Domain m → State} {Q : α × ℝ → Domain m → ℂ} {π : α → Params m}
variable {h : Input s A d δ G}
open LocalWave (Wave onRay)

theorem real_deriv {f : ℂ → ℂ} {x : ℝ} (ha : AnalyticAt ℂ f (x:ℂ)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => (f t).re) x = (iteratedDeriv n f x).re := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have he : deriv (fun t : ℝ => (f t).re) =ᶠ[𝓝 x] fun t : ℝ => (deriv f t).re := by
      filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually ha.eventually_analyticAt]
        with t ht
      exact ht.differentiableAt.hasDerivAt.real_of_complex.deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',jet_congr he n]
    exact ih ha.deriv

theorem all_orders {f : ℂ → ℂ} {x r R C : ℝ} (hr : 0 < r) (hx : |x| ≤ r)
    (hR : 2*r < R) (hf : ∀ z, ‖z‖ < R → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ C) (n : ℕ) :
    |iteratedDeriv n (fun t : ℝ => (f t).re) x| ≤ n.factorial * C / r^n := by
  have hc (z) (hz : z ∈ closedBall (x:ℂ) r) : ‖z‖ < R := by
    have ht := dist_triangle z (x:ℂ) 0
    rw [dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] at ht
    linarith [mem_closedBall.mp hz]
  have hd : DifferentiableOn ℂ f (ball 0 R) :=
    fun z hz => (hf z (mem_ball_zero_iff.mp hz)).1.differentiableWithinAt
  have ha : AnalyticAt ℂ f (x:ℂ) := hd.analyticAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr (hc _ (mem_closedBall_self hr.le))))
  rw [real_deriv ha]
  refine (Complex.abs_re_le_norm _).trans
    (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
      (DifferentiableOn.diffContOnCl ?_) ?_)
  · exact hd.mono fun z hz => mem_ball_zero_iff.mpr (hc _ (closure_ball_subset_closedBall hz))
  · exact fun z hz => (hf z (hc _ (sphere_subset_closedBall hz))).2

end
end Tidal.Realize
