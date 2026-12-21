import Tidal.Geometry.Energy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Conservation
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Evolve Geometry
open scoped ContDiff ENat Classical
variable {F G W : Scalar} {P A B t x c : ℝ}

def initial (F : Scalar) (x : ℝ) := ∫ y in (0:ℝ)..x, F (0,y)
def potential (F G : Scalar) := primitive (initial F) G

theorem first_deriv (hf : ContDiff ℝ ∞ F) (x : ℝ) :
    HasDerivAt (initial F) (F (0,x)) x := by
  have hc : Continuous (fun y => F (0,y)) := hf.continuous.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem initial_smooth (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (initial F) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (first_deriv hf x).differentiableAt,?_⟩
  rw [show deriv (initial F) = fun x => F (0,x) from funext fun x => (first_deriv hf x).deriv]
  exact hf.comp (contDiff_const.prodMk contDiff_id)

structure Primitive (F G H : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ H
  space : ∀ p, ang H p = F p
  time : ∀ p, Along p T H (G p)

/-- A primitive on the whole covering plane. -/
theorem primitive_of (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (he : ∀ p, Along p T F (ang G p)) : Primitive F G (potential F G) := by
  have hs := primitive_smooth (initial_smooth hf) hg
  have ht := primitive_T (initial F) hg.continuous
  refine ⟨hs,fun p => ?_,ht⟩
  apply Quadrature.equal (A := 0) (diff_smooth hs _) hf
  · intro r
    exact ⟨_,mix hs.contDiffAt (.of_forall ht) (value (q := AreaWave.X) hg.contDiffAt),he r⟩
  intro x
  exact (primitive_ang hs x).trans (first_deriv hf x).deriv

theorem fixed {g f : ℝ → ℝ} (h : ∀ x, ∃ d, HasDerivAt g d x ∧ HasDerivAt f d x) (a b : ℝ) :
    g b - f b = g a - f a := by
  have hd (x) (_ : x ∈ uIcc a b) : HasDerivAt (fun t => g t-f t) 0 x := by
    obtain ⟨d,hg,hf⟩ := h x
    exact (hg.sub hf).congr_deriv (sub_self d)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 0) hd
    intervalIntegrable_const
  simpa [sub_eq_zero] using he.symm

theorem Primitive.angular (h : Primitive F G W) (t x : ℝ) :
    HasDerivAt (fun y => W (t,y)) (F (t,x)) x :=
  (Weaver.angular (h.smooth.differentiable (by simp) (t,x))).congr_deriv (h.space _)

theorem Primitive.temporal (h : Primitive F G W) (t x : ℝ) :
    HasDerivAt (fun y => W (y,x)) (G (t,x)) t := at_time h.smooth.contDiffAt (h.time (t,x))

theorem Primitive.unique {Z : Scalar} (h : Primitive F G W) (k : Primitive F G Z) (p : Point) :
    W p-Z p = W (0,0)-Z (0,0) := by
  refine (fixed (g := fun y => W (p.1,y)) (f := fun y => Z (p.1,y))
    (fun x => ⟨_,h.angular _ _,k.angular _ _⟩) 0 p.2).trans ?_
  exact fixed (g := fun y => W (y,0)) (f := fun y => Z (y,0))
    (fun t => ⟨_,h.temporal _ _,k.temporal _ _⟩) 0 p.1

end
end Tidal.Conservation
