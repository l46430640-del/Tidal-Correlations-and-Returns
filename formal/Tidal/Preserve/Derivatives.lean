import Tidal.Preserve.Rank

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Preserve
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity
open scoped ContDiff Classical
variable {s : Model} {p : Point} {K : Set Point} {Y : ℕ → World}
  {hY : ∀ n, Solution s.P (Y n)}

open Stability (partials)
variable {F : ℕ → Scalar} {f : Scalar} {A P : ℝ}

theorem spatial (hf : ContDiff ℝ ∞ f) (A : ℝ) (j : ℕ) :
    iteratedDeriv j (fun x => f (A,x)) =
      fun x => partials f (List.replicate j (0,1)) (A,x) := by
  induction j generalizing f with
  | zero => simp [partials]
  | succ j ih =>
    have hd : deriv (fun x => f (A,x)) = fun x => ang f (A,x) :=
      funext fun x => (angular (hf.differentiable (by simp) (A,x))).deriv
    rw [iteratedDeriv_succ',hd,ih (Evolve.diff_smooth hf (0,1)),List.replicate_succ]
    rfl

def error (f g : Scalar) (A : ℝ) (j : ℕ) (x : ℝ) :=
  iteratedDeriv j (fun y => f (A,y)-g (A,y)) x

theorem error_eq {g : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (A : ℝ) (j : ℕ) (x : ℝ) :
    error f g A j x = partials f (List.replicate j (0,1)) (A,x) -
      partials g (List.replicate j (0,1)) (A,x) := by
  induction j generalizing f g with
  | zero => simp [error,partials]
  | succ j ih =>
    have hd : deriv (fun y => f (A,y)-g (A,y)) = fun y => ang f (A,y)-ang g (A,y) :=
      funext fun y => ((angular (hf.differentiable (by simp) (A,y))).sub
        (angular (hg.differentiable (by simp) (A,y)))).deriv
    rw [error,iteratedDeriv_succ',hd,List.replicate_succ]
    exact ih (Evolve.diff_smooth hf (0,1)) (Evolve.diff_smooth hg (0,1))

theorem continuous_error {g : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (A : ℝ) (j : ℕ) : Continuous (error f g A j) := by
  rw [show error f g A j = iteratedDeriv j (fun x => (f-g) (A,x)) from rfl,
    spatial (f := f-g) (hf.sub hg)]
  exact (smooth_partials (g := f-g) (hf.sub hg) (List.replicate j (0,1))).continuous.comp (continuous_const.prodMk continuous_id)

end
end Tidal.Preserve
