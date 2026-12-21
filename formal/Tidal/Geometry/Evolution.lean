import Tidal.Geometry.Model

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Geometry
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Tidal.Frame
open scoped ContDiff ENat
namespace Model
variable (s : Model) (p : Point)

theorem Tw : Along p T (w s.g.v)
    (s.Xd p (y s.g.v)+s.D p^2/2*w s.g.v p+u s.g.v p^2-z s.g.v p^2) := by
  have h := s.solution.driven
  have he := (value (p := p) (q := AreaWave.X) (sm_y h).contDiffAt).unique
    (((value (h.field 2).contDiffAt).sub (value (h.field 3).contDiffAt)).divConst 2)
  apply (((equation h p 2).add (equation h p 3)).divConst 2).eq
  rw [Xd,s.drive,show ang (y s.g.v) p = _ from he]
  simp only [force,pack,speeds,Matrix.cons_val,AreaWave.X,a,l,d,AreaWave.b,w,u,z,ang]
  ring

theorem Tu : Along p T (u s.g.v)
    (s.Xd p (z s.g.v)+s.D p^2/2*u s.g.v p-(1+w s.g.v p)*u s.g.v p+y s.g.v p*z s.g.v p) := by
  have h := s.solution.driven
  have he := (value (p := p) (q := AreaWave.X) (sm_z h).contDiffAt).unique
    (((value (h.field 4).contDiffAt).sub (value (h.field 5).contDiffAt)).divConst 2)
  apply (((equation h p 4).add (equation h p 5)).divConst 2).eq
  rw [Xd,s.drive,show ang (z s.g.v) p = _ from he]
  simp only [force,pack,speeds,Matrix.cons_val,AreaWave.X,a,l,d,AreaWave.b,w,u,y,z,ang]
  ring

theorem Ty : Along p T (y s.g.v)
    (s.Xd p (w s.g.v)+s.D p^2/2*y s.g.v p-y s.g.v p) := by
  apply (Quadrature.Ty s.solution.driven p).eq
  rw [s.drive,Xd]; ring

theorem Tz : Along p T (z s.g.v)
    (s.Xd p (u s.g.v)+s.D p^2/2*z s.g.v p+w s.g.v p*z s.g.v p-y s.g.v p*u s.g.v p) := by
  rw [s.drive]
  exact Quadrature.Tz s.solution.driven p

theorem logarithms :
    Along p T s.g.ell (-(s.D p^2/2)) ∧
    Along p T s.g.twist (1+(s.D p^2-AreaWave.E s.g.v p)/4) := by
  have h := s.solution.driven
  have ha : Along p T (l s.g.v) (d s.g.v p-1) :=
    (equation h p 0).eq (by simp [force,pack,speeds,d,AreaWave.b])
  have hb : Along p T (AreaWave.b s.g.v) (2+d s.g.v p-AreaWave.E s.g.v p/2) :=
    (equation h p 1).eq (by simp [force,pack,speeds,d,AreaWave.b,AreaWave.E,w,y,u,z])
  constructor
  · apply ((Along.radius p T).neg.sub ha).eq
    rw [← s.drive]
    ring
  apply ((hb.add (Along.const p T (log 2))).divConst 2).eq
  rw [← s.drive]
  ring

theorem TD : Along p T s.D
    ((1+(s.D p^2-(w s.g.v p^2+u s.g.v p^2+y s.g.v p^2+z s.g.v p^2))/4)*s.D p) := by
  apply (s.logarithms p).2.exp.eq
  rw [AreaWave.E]
  change s.D p * _ = _
  ring

theorem XD : Along p (s.transverse p) s.D
    (-(w s.g.v p*y s.g.v p+u s.g.v p*z s.g.v p)/2*s.D p) := by
  have h : s.Xd p (AreaWave.b s.g.v) + J s.g.v p = 0 := s.solution.residual p
  have hx := (s.lateral p (f := AreaWave.b s.g.v) (s.solution.driven.field 1)).eq
    (eq_neg_of_add_eq_zero_left h)
  apply (((hx.add (Along.const _ _ (log 2))).divConst 2).exp).eq
  change s.D p * _ = _
  unfold J
  ring

theorem Xf : Along p (s.transverse p) s.g.f (y s.g.v p) := by
  apply (s.lateral p s.solution.first.smooth).eq
  rw [Xd,s.solution.tilt,mul_div_cancel₀ _ (a_pos ..).ne']

theorem Xq : Along p (s.transverse p) s.g.q (factor s.g.f p*z s.g.v p) := by
  apply (s.lateral p s.solution.second.smooth).eq
  rw [Xd,s.solution.shear,mul_div_cancel₀ _ (a_pos ..).ne']

def spin := s.g.density p*exp (2*s.g.twist p)/s.K

theorem TG : Along p T s.G (-s.g.q p*s.spin p) :=
  time_deriv (contDiff_pi.mp s.field (.inr 0)) p.1 p.2 _
    (hasDerivAt_pi.mp (Marked.derivative s.solution s.A s.K s.b p.1 p.2) 0)

theorem TH : Along p T s.H (s.spin p) :=
  time_deriv (contDiff_pi.mp s.field (.inr 1)) p.1 p.2 _
    (hasDerivAt_pi.mp (Marked.derivative s.solution s.A s.K s.b p.1 p.2) 1)


end Model

end
end Tidal.Geometry
