import Tidal.Geometry.Coframe
import Tidal.Geometry.Evolution

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Geometry
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Tidal.Frame
open scoped ContDiff ENat
namespace Model
variable (s : Model) (p : Point)

theorem TN : Along p T s.N ((s.D p^2/2-tr (s.rates p))*s.N p) := by
  have ht := (Along.radius p T).neg
  have hv := (ht.sub ((s.solution.height p).divConst 2)).exp
  apply (((ht.exp.mul (s.TD p)).divConst s.K).mul hv).eq
  simp only [N,V,R,rates,Vacuum.form,tr]
  ring

theorem XN : Along p (s.transverse p) s.N ((s.rates p).a*s.N p) := by
  have hx := (Along.radius p (s.transverse p)).neg
  have hv := (hx.sub ((s.Xf p).divConst 2)).exp
  apply (((hx.exp.mul (s.XD p)).divConst s.K).mul hv).eq
  simp only [N,V,R,rates,Vacuum.form,transverse]
  ring

theorem TB : Along p T s.Bx ((1-tr (s.rates p))*s.Bx p) := by
  have h := a_pos s.g.v p
  apply ((s.TN p).div (Ta s.solution.driven p) h.ne').eq
  rw [s.drive,Bx]
  field_simp
  ring

theorem twist_rate : s.V p*s.spin p = s.D p*s.Bx p := by
  have h := s.g.pos p
  have hk := s.positive
  rw [spin,two_mul,exp_add,Bx,← s.g.light,N,R,D]
  field_simp

theorem ratio : s.U p*factor s.g.f p = s.V p := by
  rw [U,V,factor,← exp_add]
  congr 1
  ring

open Axis

theorem time_row (d : Frame.Vector) (hd : d.o = 0) (i : Axis) :
    Along p T (fun q => s.eval q d i) (timeRow (s.rates p) (s.eval p d) i) := by
  have hf := (s.solution.height p).divConst 2
  have hh := (Along.const p T d.y).add ((s.TH p).mul (Along.const _ _ d.b))
  cases i with
  | O =>
    apply ((s.TN p).mul (Along.const _ _ d.o)).eq
    simp [timeRow,eval,hd]
  | B =>
    apply ((s.TB p).mul (Along.const _ _ d.b)).eq
    simp only [timeRow,eval]
    change _ = (1-_)*_
    ring
  | Y =>
    apply ((((Along.radius p T).neg.sub hf).exp).mul hh).eq
    simp only [timeRow,eval,rates,Vacuum.form,V]
    have h := s.twist_rate p
    unfold V at h
    linear_combination d.b*h
  | X =>
    have hg := (Along.const p T d.x).add ((s.TG p).mul (Along.const _ _ d.b))
    apply (hf.exp.mul (hg.add ((s.solution.potential p).mul hh))).eq
    simp only [timeRow,eval,rates,Vacuum.form,U,Quadrature.flux]
    have h := s.ratio p
    unfold U at h
    linear_combination u s.g.v p*(d.y+s.H p*d.b)*h

theorem space_row (d : Frame.Vector) (hd : d.b = 0) (i : Axis) :
    Along p (s.transverse p) (fun q => s.eval q d i)
      (spaceRow (s.rates p) 0 (s.eval p d) i) := by
  have hf := (s.Xf p).divConst 2
  cases i with
  | O =>
    apply ((s.XN p).mul (Along.const _ _ d.o)).eq
    simp only [spaceRow,eval]
    ring
  | B =>
    simp only [spaceRow,eval,hd,mul_zero]
    exact Along.const _ _ _
  | Y =>
    simp only [spaceRow,eval,hd,mul_zero,add_zero]
    apply ((((Along.radius p (s.transverse p)).neg.sub hf).exp).mul (Along.const _ _ d.y)).eq
    simp only [rates,Vacuum.form,V,transverse]
    ring
  | X =>
    simp only [spaceRow,eval,hd,mul_zero,add_zero]
    apply (hf.exp.mul
      ((Along.const _ _ d.x).add ((s.Xq p).mul (Along.const _ _ d.y)))).eq
    simp only [rates,Vacuum.form,U]
    have h := s.ratio p
    unfold U at h
    linear_combination z s.g.v p*d.y*h


end Model

end
end Tidal.Geometry
