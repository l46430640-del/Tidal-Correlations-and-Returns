import Tidal.Quadrature.Line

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

theorem field (h : Driven v (fun _ => 1) P) (i : Fin 6) : Smooth P (coord v i) :=
  ⟨h.field i,fun t x => congrFun (h.period t x) i⟩

theorem sm_w (h : Driven v (fun _ => 1) P) : Smooth P (w v) := by
  refine ⟨((h.field 2).add (h.field 3)).div_const 2,fun t x => ?_⟩
  exact congrArg₂ (fun a b : ℝ => (a+b)/2) ((field h 2).loop t x) ((field h 3).loop t x)

theorem sm_u (h : Driven v (fun _ => 1) P) : Smooth P (u v) := by
  refine ⟨((h.field 4).add (h.field 5)).div_const 2,fun t x => ?_⟩
  exact congrArg₂ (fun a b : ℝ => (a+b)/2) ((field h 4).loop t x) ((field h 5).loop t x)

theorem equation (h : Driven v (fun _ => 1) P) (r : Point) (i : Fin 6) :
    Along r T (coord v i) (force (v r) i-speeds (v r) i*ang (coord v i) r) := by
  have hd := h.law r.1 r.2 i
  have hx : deriv (col (row v r.1) i) r.2 = ang (coord v i) r :=
    (angular ((h.field i).differentiable (by simp) r)).deriv
  rw [one_mul,rhs,hx] at hd
  exact time_deriv (h.field i) r.1 r.2 _ hd

theorem Ta (h : Driven v (fun _ => 1) P) (r : Point) :
    Along r T (a v) (a v r*(d v r-1)) :=
  ((equation h r 0).eq (by simp [force,pack,speeds,d,b])).exp

theorem Ty (h : Driven v (fun _ => 1) P) (r : Point) :
    Along r T (y v) (a v r*ang (w v) r+(d v r-1)*y v r) := by
  have he := (value (p := r) (q := AreaWave.X) (sm_w h).smooth.contDiffAt).unique
    (((value (h.field 2).contDiffAt).add (value (h.field 3).contDiffAt)).divConst 2)
  apply (((equation h r 2).sub (equation h r 3)).divConst 2).eq
  rw [show ang (w v) r = _ from he]
  simp only [force,pack,speeds,Matrix.cons_val,AreaWave.X,a,l,d,b,y,ang]
  ring

theorem Tz (h : Driven v (fun _ => 1) P) (r : Point) :
    Along r T (z v) (a v r*ang (u v) r+d v r*z v r+w v r*z v r-y v r*u v r) := by
  have he := (value (p := r) (q := AreaWave.X) (sm_u h).smooth.contDiffAt).unique
    (((value (h.field 4).contDiffAt).add (value (h.field 5).contDiffAt)).divConst 2)
  apply (((equation h r 4).sub (equation h r 5)).divConst 2).eq
  rw [show ang (u v) r = _ from he]
  simp only [force,pack,speeds,Matrix.cons_val,AreaWave.X,a,l,d,b,w,y,u,z,ang]
  ring

end
end Tidal.Quadrature
