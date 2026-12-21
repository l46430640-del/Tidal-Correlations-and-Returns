import Tidal.Quadrature.Constraint

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Quadrature
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Evolve
open scoped ContDiff ENat
variable {A B P t x κ θ c : ℝ} {F G Q : Scalar} {v : Sheet} {p : Collar.Piece}
  {o : Turn.Orbit} {f : ℝ → ℝ}
variable {R : Row} {j : Fin 6} {r : Point}
open Amplify
variable {g : World}
namespace Solution
variable (h : Solution P g)
include h

theorem df (A x : ℝ) :
    deriv (cut g.f A) x = y g.v (A,x)/a g.v (A,x) :=
  (congrFun (Evolve.slope h.first.smooth A) x).trans (h.tilt _)

theorem dq (A x : ℝ) :
    deriv (cut g.q A) x = g.density (A,x)*exp (-g.f (A,x))*z g.v (A,x) := by
  rw [Evolve.slope h.second.smooth,cut,h.shear,g.scale,← g.light]
  have := g.pos (A,x)
  field_simp

theorem residual (p : Point) : constraint g.v p = 0 := by
  have hx : deriv (col (row g.v p.1) 1) p.2 = ang (b g.v) p :=
    (angular ((h.driven.field 1).differentiable (by simp) p)).deriv
  unfold constraint
  rw [← hx]
  exact h.balanced p.1 p.2

theorem momentum (A x : ℝ) : (g.record A).constraint x = 0 := by
  have hb := (h.driven.field 1).differentiable (by simp) (A,x)
  change g.defect (A,x) = 0
  rw [World.factorized hb (h.first.smooth.differentiable (by simp) _) (h.tilt _),h.residual,mul_zero]

theorem sm_n : ContDiff ℝ ∞ g.density :=
  (contDiff_fst.neg.sub (h.driven.field 0)).exp

theorem sm_d : ContDiff ℝ ∞ g.twist :=
  ((h.driven.field 1).add contDiff_const).div_const 2

theorem valid (A x : ℝ) : (g.record A).Valid x := by
  refine ⟨fun j => ?_,(cut_smooth h.sm_d A).contDiffAt,
    (cut_smooth h.second.smooth A).contDiffAt,g.pos _,h.dq A x,h.momentum A x⟩
  have hf := (cut_smooth h.first.smooth A).contDiffAt (x := x)
  have hn := (cut_smooth h.sm_n A).contDiffAt (x := x)
  cases j with
  | f => exact hf
  | w => exact (cut_smooth (sm_w h.driven).smooth A).contDiffAt
  | n => exact hn
  | M => exact (hn.mul ((contDiffAt_const (c := A)).add hf).exp).mul (cut_smooth (sm_u h.driven).smooth A).contDiffAt
  | F => exact (hn.mul hf.neg.exp).mul (cut_smooth (sm_z h.driven) A).contDiffAt

theorem loop (A : ℝ) : (g.record A).move P = g.record A := by
  apply Collar.Piece.ext
  intro x
  have hv : g.v (A,x+P) = g.v (A,x) := h.driven.period A x
  have hf : g.f (A,x+P) = g.f (A,x) := h.first.loop A x
  refine ⟨fun j => ?_,?_,h.second.loop A x⟩
  · cases j <;> simp [Collar.Piece.move,World.record,World.density,World.ell,
      cut,l,w,u,z,hv,hf]
  · simp [Collar.Piece.move,World.record,World.twist,b,cut,hv]

end Solution

end
end Tidal.Quadrature
