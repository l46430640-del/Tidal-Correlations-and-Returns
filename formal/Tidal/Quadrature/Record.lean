import Tidal.Quadrature.World
import Tidal.Collar.Install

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

namespace World

def ell (g : World) (p : Point) := -p.1-l g.v p
def density (g : World) (p : Point) := exp (g.ell p)
def twist (g : World) (p : Point) := (b g.v p + log 2)/2

def record (g : World) (A : ℝ) : Collar.Piece where
  p
    | .f => cut g.f A
    | .w => cut (w g.v) A
    | .n => cut g.density A
    | .M => fun x => g.density (A,x)*exp (A+g.f (A,x))*u g.v (A,x)
    | .F => fun x => g.density (A,x)*exp (-g.f (A,x))*z g.v (A,x)
  d := cut g.twist A
  q := cut g.q A

theorem pos (g : World) (r : Point) : 0 < g.density r := exp_pos _

theorem light (g : World) (r : Point) : exp (-r.1)/g.density r = a g.v r := by
  rw [density,ell,exp_sub,a]
  field_simp

theorem scale (g : World) (r : Point) :
    factor g.f r = exp (-r.1) * exp (-g.f r) := by rw [factor,neg_add,exp_add]

theorem inverse (h : Through P A p g) (hp : ∀ x, p.Valid x) : g.record A = p := by
  apply Collar.Piece.ext
  intro x
  have he : g.v (A,x) = Moor.data A p x := congrFun h.start _
  have hf : g.f (A,x) = p.p .f x := congrFun h.initial_f x
  have hn := (hp x).positive
  have hd : g.density (A,x) = p.p .n x := by
    rw [density,ell,l,he]
    change exp (-A-(-A-log (p.p .n x))) = _
    rw [sub_sub_cancel,exp_log hn]
  have hv (i : Fin 6) : g.v (A,x) i = Moor.data A p x i := congrFun he i
  obtain ⟨hw,_,hm,hz⟩ := Moor.unpack (v := row g.v A) (x := x)
    (l := -A-log (p.p .n x)) (b := 2*p.d x-log 2)
    (w := p.U A 0 x) (y := p.U A 2 x) (u := p.U A 1 x) (z := p.U A 3 x) he
  refine ⟨fun j => ?_,?_,congrFun h.initial_q x⟩
  · cases j with
    | f => exact hf
    | w => exact hw
    | n => exact hd
    | M =>
      change g.density (A,x)*exp (A+g.f (A,x))*M (row g.v A) x = _
      rw [hd,hf,hm]
      simp only [Collar.Piece.U,exp_neg]
      field_simp
    | F =>
      change g.density (A,x)*exp (-g.f (A,x))*N (row g.v A) x = _
      rw [hd,hf,hz]
      simp only [Collar.Piece.U,exp_neg]
      field_simp
  · change (g.v (A,x) 1 + log 2)/2 = _
    rw [hv]
    change (2*p.d x-log 2+log 2)/2 = _
    ring

end World

end
end Tidal.Quadrature
