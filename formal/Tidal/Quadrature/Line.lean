import Tidal.Moor.Existence
import Tidal.AreaWave.Primitive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Quadrature
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Evolve
open scoped ContDiff ENat
variable {A B P t x κ θ c : ℝ} {F G Q : Scalar} {v : Sheet} {p : Collar.Piece}
  {o : Turn.Orbit} {f : ℝ → ℝ}

structure Smooth (P : ℝ) (F : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ F
  loop : ∀ t, Function.Periodic (cut F t) P

def integrate (A : ℝ) (f : ℝ → ℝ) (F : Scalar) (p : Point) :=
  f p.2 + ∫ s in A..p.1, F (s,p.2)

theorem initial (A : ℝ) (f : ℝ → ℝ) (F : Scalar) : cut (integrate A f F) A = f := by
  funext x; simp [cut,integrate]

theorem smooth_integrate (A : ℝ) (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f P)
    (hg : Smooth P F) : Smooth P (integrate A f F) := by
  have hi := primitive_smooth (f := fun _ => (0:ℝ)) contDiff_const hg.smooth
  have hc := hi.comp (show ContDiff ℝ ∞ (fun p : Point => (A,p.2)) by fun_prop)
  have he : integrate A f F = fun p => f p.2 + (primitive (fun _ => 0) F p -
      primitive (fun _ => 0) F (A,p.2)) := by
    funext p
    have ht : Continuous (fun s => F (s,p.2)) :=
      hg.smooth.continuous.comp (continuous_id.prodMk continuous_const)
    simp only [integrate,primitive,zero_add]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ht.intervalIntegrable (μ := volume) 0 A) (ht.intervalIntegrable (μ := volume) A p.1)]
    ring
  constructor
  · rw [he]
    exact (hf.comp contDiff_snd).add (hi.sub hc)
  · intro t x
    have hh (s) : F (s,x+P) = F (s,x) := hg.loop s x
    simp only [cut,integrate,hp x,hh]

theorem slope (A : ℝ) (f : ℝ → ℝ) (hg : Continuous F) (t x : ℝ) :
    HasDerivAt (fun s => integrate A f F (s,x)) (F (t,x)) t := by
  have hc : Continuous (fun s => F (s,x)) := hg.comp (continuous_id.prodMk continuous_const)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) A t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (f x)

theorem time_deriv (h : ContDiff ℝ ∞ F) (t x d : ℝ)
    (hd : HasDerivAt (fun s => F (s,x)) d t) : Along (t,x) T F d :=
  (value h.contDiffAt).eq ((radial (h.differentiable (by simp) (t,x))).unique hd)

theorem step (h : Smooth P F) (hi : Smooth P (integrate A f F)) (p : Point) :
    Along p T (integrate A f F) (F p) :=
  time_deriv hi.smooth p.1 p.2 _ (slope _ _ h.smooth.continuous _ _)

theorem equal (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (he : ∀ p, ∃ d, Along p T F d ∧ Along p T G d)
    (h₀ : ∀ x, F (A,x) = G (A,x)) (p : Point) : F p = G p := by
  have hd (s : ℝ) : HasDerivAt (fun y => F (y,p.2)-G (y,p.2)) 0 s := by
    obtain ⟨_,h₁,h₂⟩ := he (s,p.2)
    exact ((at_time hf.contDiffAt h₁).sub (at_time hg.contDiffAt h₂)).congr_deriv (sub_self _)
  have hm := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) (fun x _ => (hd x).hasDerivWithinAt)
    (C := 0) (by simp) (mem_univ A) (mem_univ p.1)
  simpa [h₀,sub_eq_zero] using hm

end
end Tidal.Quadrature
