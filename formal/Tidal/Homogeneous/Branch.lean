import Tidal.Reduced.Light

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Homogeneous
noncomputable section
open scoped NNReal

open Real Quadrature AreaWave Evolve Amplify
open scoped ContDiff ENat
variable {g G : World} {P t s x y A B C α β q : ℝ} {p : Weaver.Point}

/-- A homogeneous area solution, with the shear Q fixed and the
first marked direction expanding toward the singularity. -/
structure Uniform (P : ℝ) (g : World) : Prop extends Solution P g where
  constant : ∀ t x, Reduced.full g (t,x) = Reduced.full g (t,0)

structure Branch (P : ℝ) (g : World) : Prop extends Uniform P g where
  shear_zero : ∀ p, g.q p = g.q (0,0)
  sign : ∃ t, 0 < w g.v (t,0)

def density (g : World) (t : ℝ) := g.density (t,0)
def twist (g : World) (t : ℝ) := g.twist (t,0)
def velocity (g : World) (t : ℝ) := w g.v (t,0)
def strength (g : World) (t : ℝ) := d g.v (t,0)
def momentum (g : World) (t : ℝ) := density g t * velocity g t
def energy (g : World) (t : ℝ) := density g t*(1+(velocity g t^2+2*strength g t)/4)

theorem positive (g : World) (t : ℝ) : 0 < density g t := exp_pos _
theorem strong (g : World) (t : ℝ) : 0 < strength g t := exp_pos _

namespace Uniform
variable (h : Uniform P g)
include h

theorem sheet (t x : ℝ) : g.v (t,x) = g.v (t,0) :=
  congrArg Reduced.six (h.constant t x)

theorem uniformF (t x : ℝ) : g.f (t,x) = g.f (t,0) :=
  congrArg Reduced.height (h.constant t x)

theorem ode (t : ℝ) (i : Fin 6) :
    HasDerivAt (fun s => g.v (s,0) i) (force (g.v (t,0)) i) t := by
  have hh := h.driven.law t 0 i
  have he : col (row g.v t) i = fun _ => g.v (t,0) i :=
    funext fun x => congrFun (h.sheet t x) i
  simpa only [rhs,he,deriv_const',one_mul,mul_zero,sub_zero] using! hh
end Uniform

namespace Branch
variable (h : Branch P g)
include h

theorem quiet (t x : ℝ) :
    u g.v (t,x) = 0 ∧ AreaWave.y g.v (t,x) = 0 ∧ z g.v (t,x) = 0 := by
  have hu := at_time h.second.smooth.contDiffAt (h.potential (t,x))
  have hf : cut g.f t = fun _ => g.f (t,0) := funext (h.uniformF t)
  have hq : g.q = fun _ => g.q (0,0) := funext h.shear_zero
  have hs := h.toSolution.df t x
  have hz := h.toSolution.dq t x
  rw [hq] at hu
  have he := hu.unique (hasDerivAt_const t _)
  rw [hf,deriv_const'] at hs
  have hq' : cut g.q t = fun _ => g.q (0,0) := funext fun x => h.shear_zero (t,x)
  rw [hq',deriv_const'] at hz
  have hh := g.pos (t,x)
  have hp := a_pos g.v (t,x)
  exact ⟨(mul_eq_zero.mp he).resolve_left (exp_ne_zero _),
    (div_eq_zero_iff.mp hs.symm).resolve_right hp.ne',
    (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero hh.ne' (exp_ne_zero _))⟩

theorem shape (t x : ℝ) :
    g.v (t,x) = pack (l g.v (t,0)) (b g.v (t,0)) (velocity g t) 0 0 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := h.quiet t 0
  rw [h.sheet]
  simp only [u,AreaWave.y,z] at h₁ h₂ h₃
  funext i
  fin_cases i <;> simp [l,b,pack,velocity,w] <;> linarith

end Branch

end
end Tidal.Homogeneous
