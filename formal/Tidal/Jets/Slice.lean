import Tidal.Jets.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Jets
noncomputable section
open scoped NNReal

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  {f g : ℂ × P → ℂ} {p : P} {x : ℂ × P} {r t : ℝ}

def onLine (f : ℂ × P → ℂ) (p : P) (x : ℝ) := (f (x,p)).re

theorem complex_line_deriv (hf : DifferentiableAt ℂ f (t,p)) :
    HasDerivAt (fun s : ℝ => f (s,p)) (D (axis P) f (t,p)) t := by
  have ht : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
  have h := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    (ht.prodMk (hasDerivAt_const t p))
  exact h

theorem line_deriv (hf : DifferentiableAt ℂ f (t,p)) :
    HasDerivAt (onLine f p) (D (axis P) f (t,p)).re t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (complex_line_deriv hf)
  exact h

theorem line_at [FiniteDimensional ℂ P] (hf : Local ((t:ℂ),p) f) (k : ℕ) :
    iteratedDeriv k (onLine f p) t = ((D (axis P))^[k] f (t,p)).re := by
  have he : ∀ j, iteratedDeriv j (onLine f p) =ᶠ[𝓝 t]
      onLine ((D (axis P))^[j] f) p := by
    intro j
    induction j with
    | zero => rw [iteratedDeriv_zero]; exact EventuallyEq.rfl
    | succ j ih =>
      rw [iteratedDeriv_succ,Function.iterate_succ_apply']
      refine ih.deriv.trans ?_
      have ht : Tendsto (fun s : ℝ => ((s:ℂ),p)) (𝓝 t) (𝓝 ((t:ℂ),p)) := by
        exact (Complex.continuous_ofReal.prodMk (continuous_const (y := p))).tendsto t
      filter_upwards [ht.eventually (hf.iterate (axis P) j)] with t ht'
      exact (line_deriv ht').deriv
  exact (he k).self_of_nhds

theorem line_zero [FiniteDimensional ℂ P] (hf : Local (0,p) f) (k : ℕ) :
    iteratedDeriv k (onLine f p) 0 = ((D (axis P))^[k] f (0,p)).re := by
  have hf' : Local (((0:ℝ):ℂ),p) f := by simpa
  simpa using line_at hf' k

/-- Reality of the spatial derivatives only uses reality in a local
real interval and holomorphy at the point. -/
theorem line_real (hd : DifferentiableAt ℂ f (t,p))
    (hr : ∀ᶠ s : ℝ in 𝓝 t, (f (s,p)).im = 0) :
    (D (axis P) f (t,p)).im = 0 := by
  have h := complex_line_deriv hd
  have hm : HasDerivAt (fun s : ℝ => (f (s,p)).im) (D (axis P) f (t,p)).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  exact hm.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hr)

theorem line_real_jets [FiniteDimensional ℂ P] (hd : Local (0,p) f)
    (hr : ∀ᶠ s : ℝ in 𝓝 0, (f (s,p)).im = 0) (k : ℕ) :
    ((D (axis P))^[k] f (0,p)).im = 0 := by
  have he : ∀ j, ∀ᶠ s : ℝ in 𝓝 0, ((D (axis P))^[j] f (s,p)).im = 0 := by
    intro j
    induction j with
    | zero => exact hr
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have ht : Tendsto (fun s : ℝ => ((s:ℂ),p)) (𝓝 0) (𝓝 ((0:ℂ),p)) := by
        simpa using ((Complex.continuous_ofReal.prodMk (continuous_const (y := p))).tendsto 0)
      filter_upwards [ht.eventually (hd.iterate (axis P) j), eventually_eventually_nhds.mpr ih]
        with s hs hs'
      exact line_real hs hs'
  simpa only [Complex.ofReal_zero] using (he k).self_of_nhds

end
end Tidal.Jets
