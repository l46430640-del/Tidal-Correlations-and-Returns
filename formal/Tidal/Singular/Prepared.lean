import Tidal.Singular.Source

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {b : α × ℝ → X → Free} {u v : α × ℝ → X → State}

/-- Bounds on the unperturbed terminal lines, before solving for the
seven corrections. -/
structure Prepared (B : Band α) (R : Submodule ℝ X) (b : α × ℝ → X → Free) : Prop where
  g : Mild B R (fun z x => (b z x).g)
  f : Mild B R (fun z x => (b z x).f)
  d : Mild B R (fun z x => (b z x).d)
  l : Mild B R (fun z x => (b z x).l)
  m : Mild B R (fun z x => (b z x).m)
  s : Mild B R (fun z x => (b z x).s)
  lx : Mild B R (fun z x => (b z x).lx)
  mx : Mild B R (fun z x => (b z x).mx)
  sx : Mild B R (fun z x => (b z x).sx)
  inv : Mild B R (fun z x => Complex.exp (-(b z x).l))
  rho : Fast B R (fun z x => (b z x).ρ)
  rad : Fast B R (fun z x => (b z x).rad)
  pol : Fast B R (fun z x => Complex.exp (2*(b z x).γ*(b z x).T - 2*((b z x).T + (b z x).f)))
  curv : Fast B R (fun z x => Complex.exp (2*(b z x).γ*(b z x).T + 2*(b z x).d))

namespace Prepared
variable (q : Prepared B R b)
include q

theorem first :
    Prepared B (R.prod (realVec Slot)) (fun z x => b z x.1) :=
  ⟨q.g.first, q.f.first, q.d.first, q.l.first,
    q.m.first, q.s.first, q.lx.first, q.mx.first,
    q.sx.first, q.inv.first, q.rho.first, q.rad.first,
    q.pol.first, q.curv.first⟩

variable (h : ∀ j, Mild B R (fun z x => u z x j))
include h

theorem speed : Mild B R (fun z x => (b z x).speed (u z x)) :=
  q.g.add ((q.rho.mild.pow 2).mul (h .w))

theorem height : Mild B R (fun z x => (b z x).height (u z x)) :=
  q.f.add (q.rho.mild.mul (h .f))

theorem twist : Mild B R (fun z x => (b z x).twist (u z x)) :=
  q.d.add (q.rho.mild.mul (h .d))

theorem logn : Mild B R (fun z x => (b z x).logn (u z x)) :=
  q.l.add (q.rho.mild.mul (h .l))

theorem momentum : Mild B R (fun z x => (b z x).momentum (u z x)) :=
  q.m.add (q.rho.mild.mul (h .m))

theorem slope : Mild B R (fun z x => (b z x).slope (u z x)) :=
  q.s.add (q.rho.mild.mul (h .s))

theorem invn : Mild B R (fun z x => (b z x).invn (u z x)) := by
  simp only [Free.invn,Free.logn,neg_add,Complex.exp_add]
  exact q.inv.mul (q.rho.mul (h .l)).neg.exp_mild

theorem pol_small : Fast B R (fun z x => (b z x).pol (u z x)) := by
  have he (p : Free) (y : State) : p.pol y =
      Complex.exp (2*p.γ*p.T - 2*(p.T+p.f)) * Complex.exp (-(2*(p.ρ*y .f))) := by
    rw [Free.pol,Free.height,← Complex.exp_add]
    congr 1
    ring
  simp only [he]
  exact q.pol.mul ((Mild.const (c := 2) (by simp)).mul_fast (q.rho.mul (h .f))).neg.exp_mild

theorem curv_small : Fast B R (fun z x => (b z x).curv (u z x)) := by
  have he (p : Free) (y : State) : p.curv y =
      Complex.exp (2*p.γ*p.T + 2*p.d) * Complex.exp (2*(p.ρ*y .d)) := by
    rw [Free.curv,Free.twist,← Complex.exp_add]
    congr 1
    ring
  simp only [he]
  exact q.curv.mul ((Mild.const (c := 2) (by simp)).mul_fast (q.rho.mul (h .d))).exp_mild

end Prepared

end
end Tidal.Singular
