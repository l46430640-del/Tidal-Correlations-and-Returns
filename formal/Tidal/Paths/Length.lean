import Tidal.Paths.Lifetime

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

/-- Coordinate lifts; transverse, first and second orbit coordinates. -/
structure Route where
  T : ℝ → ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ

namespace Route
variable (γ : Route)

def point (t : ℝ) : Point := (γ.T t,γ.x t)
def vector (t : ℝ) : Frame.Vector :=
  ⟨deriv γ.T t,deriv γ.y t,deriv γ.z t,deriv γ.x t⟩

def rate (s : Model) (t : ℝ) :=
  √(-s.metric (γ.point t) (γ.vector t) (γ.vector t))

def length (s : Model) (a b : ℝ) := ∫ t in a..b, γ.rate s t

structure Causal (s : Model) (a b : ℝ) : Prop where
  order : a ≤ b
  time : AbsolutelyContinuousOnInterval γ.T a b
  position : AbsolutelyContinuousOnInterval γ.x a b
  first : AbsolutelyContinuousOnInterval γ.y a b
  second : AbsolutelyContinuousOnInterval γ.z a b
  directed : ∀ᵐ t : ℝ, t ∈ Icc a b → 0 ≤ deriv γ.T t ∧
    s.metric (γ.point t) (γ.vector t) (γ.vector t) ≤ 0

variable {s : Model} {γ : Route}

theorem Causal.site (h : γ.Causal s a b) : ContinuousOn γ.point (uIcc a b) :=
  h.time.continuousOn.prodMk h.position.continuousOn

theorem Causal.measurable (h : γ.Causal s a b) :
    AEStronglyMeasurable (γ.rate s) (volume.restrict (uIoc a b)) := by
  let μ := volume.restrict (uIoc a b)
  have hf {F : Point → ℝ} (hc : Continuous F) :
      AEMeasurable (fun t => F (γ.point t)) μ :=
    ((hc.comp_continuousOn h.site).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have hd (f : ℝ → ℝ) : AEMeasurable (deriv f) μ := (measurable_deriv f).aemeasurable
  have hu : Continuous s.U := (s.solution.first.smooth.continuous.div_const 2).rexp
  have hv : Continuous s.V :=
    (continuous_fst.neg.sub (s.solution.first.smooth.continuous.div_const 2)).rexp
  have hg : Continuous s.G := (contDiff_pi.mp s.field (.inr 0)).continuous
  have hj : Continuous s.H := (contDiff_pi.mp s.field (.inr 1)).continuous
  have hb : Continuous s.Bx := s.smooth_N.continuous.div
    (Quadrature.sm_a s.solution.driven).continuous (fun _ => (a_pos ..).ne')
  have hy := (hd γ.z).add ((hf hj).mul (hd γ.x))
  have hz := ((hd γ.y).add ((hf hg).mul (hd γ.x))).add
    ((hf s.solution.second.smooth.continuous).mul hy)
  have he := (hf s.smooth_N.continuous).mul (hd γ.T)
  have hx := (hf hu).mul hz
  have hi := (hf hv).mul hy
  have hl := (hf hb).mul (hd γ.x)
  have hr := ((((he.neg.mul he).add (hx.mul hx)).add (hi.mul hi)).add (hl.mul hl)).neg
  exact (continuous_sqrt.measurable.comp_aemeasurable hr).aestronglyMeasurable

theorem Causal.integrable (h : γ.Causal s a b) :
    IntervalIntegrable (γ.rate s) volume a b := by
  have hi := h.time.intervalIntegrable_deriv.mul_continuousOn
    (s.smooth_N.continuous.comp_continuousOn h.site)
  apply hi.mono_fun' h.measurable
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [h.directed] with t ht hh
  rw [min_eq_left h.order,max_eq_right h.order] at hh
  obtain ⟨hT,_⟩ := ht (Ioc_subset_Icc_self hh)
  rw [Real.norm_eq_abs,rate,abs_of_nonneg (sqrt_nonneg _)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hT (s.Npos _).le,?_⟩
  unfold Model.metric Frame.inner
  rw [show s.eval (γ.point t) (γ.vector t) Axis.O = s.N (γ.point t)*deriv γ.T t from rfl]
  change _ ≤ (deriv γ.T t*s.N (γ.point t))^2
  nlinarith only [sq_nonneg (s.eval (γ.point t) (γ.vector t) Axis.X),
    sq_nonneg (s.eval (γ.point t) (γ.vector t) Axis.Y),
    sq_nonneg (s.eval (γ.point t) (γ.vector t) Axis.B)]

end Route

end
end Tidal.Paths
