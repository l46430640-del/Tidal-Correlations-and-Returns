import Tidal.Homogeneous.Constants
import Tidal.Regularity.Limits

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Homogeneous
noncomputable section
open scoped NNReal

open Real Quadrature AreaWave Evolve Amplify
open scoped ContDiff ENat
variable {g G : World} {P t s x y A B C α β q : ℝ} {p : Weaver.Point}
open Stability

def displaced {ι : Type} (x : ℝ) (f : Point → Vec ι) (p : Point) := f (p.1,p.2+x)

theorem translate {ι : Type} [Fintype ι] {f : Point → Vec ι} {E : System ι}
    (h : Sol E P f) (x : ℝ) : Sol E P (displaced x f) := by
  have hd : ContDiff ℝ ∞ (displaced x f) :=
    h.smooth.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  refine ⟨hd,fun t y => ?_,?_⟩
  · simp only [displaced,add_right_comm y P x]
    exact h.period t (y+x)
  rintro ⟨t,y⟩
  have hs (i) := (contDiff_pi.mp h.smooth i).differentiable (by simp) (t,y+x)
  have hu (i) := (contDiff_pi.mp hd i).differentiable (by simp) (t,y)
  have hx : Stability.X (displaced x f) (t,y) = Stability.X f (t,y+x) := by
    funext i
    exact (Weaver.angular (hu i)).unique ((Weaver.angular (hs i)).comp_add_const y x)
  have ht : Stability.T (displaced x f) (t,y) = Stability.T f (t,y+x) := by
    funext i
    exact (Weaver.radial (hu i)).unique (Weaver.radial (hs i))
  rw [hx,ht,h.flow]
  rfl

theorem uniform (hp : 0 < P) (hg : Solution P g)
    (hA : ∀ x, Reduced.full g (A,x) = Reduced.full g (A,0)) : Uniform P g := by
  refine ⟨hg,fun t x => ?_⟩
  have he := Stability.unique hp (Reduced.sol hg) (translate (Reduced.sol hg) x)
    (A := A) (fun y => (hA _).trans (hA _).symm)
  simpa only [displaced,zero_add] using congrFun he (t,0)

def mixed (g : World) (t : ℝ) := density g t * exp (t+g.f (t,0))*u g.v (t,0)

namespace Uniform
variable (h : Uniform P g)
include h

theorem invariant (s t : ℝ) : mixed g s = mixed g t := by
  have hg := h.toSolution
  refine conserved (fun t => ?_) _ _
  have hd := h.dn t
  have hf := AreaWave.at_time hg.first.smooth.contDiffAt (hg.height (t,0))
  have hz := hg.dq t 0
  have hq : cut g.q t = fun _ => g.q (t,0) :=
    funext fun x => congrArg Reduced.shear (h.constant t x)
  rw [hq,deriv_const'] at hz
  have he : z g.v (t,0) = 0 :=
    (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero (g.pos _).ne' (exp_ne_zero _))
  have hu : HasDerivAt (fun t => u g.v (t,0))
      ((strength g t-(1+w g.v (t,0)))*u g.v (t,0)) t := by
    apply (((h.ode t 4).add (h.ode t 5)).div_const 2).congr_deriv
    simp only [z] at he
    simp [force,pack,strength,d,b,w,u]
    linear_combination (g.v (t,0) 2 - g.v (t,0) 3)/2 * he
  apply ((hd.mul (((hasDerivAt_id' t).add hf).exp)).mul hu).congr_deriv
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

theorem branch (h₀ : mixed g A = 0) (hp : 0 < velocity g A) : Branch P g := by
  have hu (t) : u g.v (t,0) = 0 :=
    (mul_eq_zero.mp ((h.invariant t A).trans h₀)).resolve_left
      (mul_ne_zero (positive _ _).ne' (exp_ne_zero _))
  refine ⟨h,fun p => ?_,A,hp⟩
  have he : g.q p = g.q (p.1,0) := congrArg Reduced.shear (h.constant p.1 p.2)
  rw [he]
  apply conserved (f := fun t => g.q (t,0))
  intro t
  apply (at_time h.second.smooth.contDiffAt (h.potential (t,0))).congr_deriv
  rw [flux,hu,mul_zero]

end Uniform

end
end Tidal.Homogeneous
