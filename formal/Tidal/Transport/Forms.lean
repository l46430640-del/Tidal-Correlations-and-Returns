import Tidal.Transport.Encode

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

open Liouville Scattering Uniqueness
open FreeFall (track tangentAt)

variable {g : FinalGauge r.o r.offset} {a l : ℝ}

variable {z w : Space} {ξ η : Plane} {i : Fin 2}

def tangent (s : Model) (r : Reference) (z w : Space) : Space :=
  let x := z.1.2 0
  let v := w.1.2 0
  let d := w.1.2 1-((w.1.1 0*s.b 0 x+z.1.1 0*(deriv (s.b 0) x*v))+
    (w.1.1 1*s.b 1 x+z.1.1 1*(deriv (s.b 1) x*v)))
  ((push r w.1.1,![exp r.κ*v,scale s r*d]),
    ![factor s r*(w.2 0+s.b 0 x*v),scale s r*(w.2 1+s.b 1 x*v)])

theorem linear (a b : ℝ) : HasDerivAt (fun t : ℝ => a+t*b) b 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a

theorem derivative (s : Model) (r : Reference) (z w : Space) :
    fderiv ℝ (encode s r) z w = tangent s r z w := by
  have hl : HasDerivAt (fun t : ℝ => z+t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
  have he := ((smooth_encode s r).differentiable (by simp) z).hasFDerivAt
  apply (he.comp_hasDerivAt_of_eq 0 hl (by simp)).unique
  let v := fun t : ℝ => z+t • w
  have hx : HasDerivAt (fun t => (v t).1.2 0) (w.1.2 0) 0 := linear ..
  have hp : HasDerivAt (fun t => (v t).1.2 1) (w.1.2 1) 0 := linear ..
  have hμ (i) : HasDerivAt (fun t => (v t).1.1 i) (w.1.1 i) 0 := linear ..
  have hξ (i) : HasDerivAt (fun t => (v t).2 i) (w.2 i) 0 := linear ..
  have hb (i) := ((s.initial.smooth i).differentiable (by simp) (z.1.2 0)).hasDerivAt
  have hd (i) := (hμ i).mul ((hb i).comp_of_eq 0 hx (by simp [v]))
  have hg (i) := (hξ i).add ((antiderivative_diff (s.initial.smooth i) _).comp 0 hx)
  have hz : v 0 = z := by simp [v]
  simp only [Function.comp_apply,hz] at hd hg
  refine ((hasDerivAt_pi.mpr ?_).prodMk (hasDerivAt_pi.mpr ?_)).prodMk (hasDerivAt_pi.mpr ?_)
  · intro i; fin_cases i
    · exact hμ 0
    exact (hμ 1).const_mul _
  · intro i; fin_cases i
    · exact (r.angle_diff _).comp 0 hx
    exact (hp.sub ((hd 0).add (hd 1))).const_mul _
  intro i; fin_cases i
  · exact (hg 0).const_mul _
  exact (hg 1).const_mul _

theorem one_form (s : Model) (r : Reference) (z v : Space) :
    Optical.form (encode s r z) (fderiv ℝ (encode s r) z v) =
      factor s r * Optical.form z v := by
  rw [derivative]
  simp only [Optical.form_apply,encode,tangent,launch,inject,push,shift,Matrix.cons_val,factor]
  ring

theorem two_form (s : Model) (r : Reference) (z v w : Space) :
    (Optical.form.flip-Optical.form) (fderiv ℝ (encode s r) z v)
      (fderiv ℝ (encode s r) z w) = factor s r * (Optical.form.flip-Optical.form) v w := by
  rw [derivative,derivative]
  simp only [sub_apply,ContinuousLinearMap.flip_apply,Optical.form_apply,
    tangent,push,Matrix.cons_val,factor]
  ring

end
end Tidal.Transport
