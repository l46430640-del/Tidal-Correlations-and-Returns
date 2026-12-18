import Tidal.Vacuum.Coframe

open Set Filter Topology Real
namespace Tidal.Vacuum
noncomputable section
open Tidal.Frame Tidal.Domain Tidal.Weaver
open scoped Classical ContDiff

open Axis
variable {g : Weaver.Metric} {p : Point}
variable (s : Cylinder g) (hp : 0 < p.1)
include s hp

theorem TN : Along p (time p) (N g) ((g.d p-tr (rates g p))*N g p) := by
  apply (((Weaver.Development.Tr p).mul (s.Tβ hp).exp).mul (s.TU hp).neg.exp).eq
  unfold rates form N tr Weaver.Metric.d Weaver.Metric.E
  ring

theorem XN : Along p (side g p) (N g) ((rates g p).a*N g p) := by
  apply (((Weaver.Development.Xr g p).mul (s.Xβ hp).exp).mul (s.XU hp).neg.exp).eq
  simp only [rates,form,N,Weaver.Metric.J]
  ring

theorem TB : Along p (time p) (Bx g) ((1-tr (rates g p))*Bx g p) := by
  have hm := s.mpos hp
  apply ((TN s hp).div ((Weaver.Development.Tr p).mul (s.Tm hp)) (mul_pos hp hm).ne').eq
  unfold Bx
  field_simp
  ring

theorem twist_rate : V g p*(g.φ p*g.m p) = g.D p*Bx g p := by
  have hm := s.mpos hp
  unfold V Weaver.Metric.φ Weaver.Metric.D Bx N
  field_simp

omit s hp in
theorem ratio (g : Weaver.Metric) (p : Point) : U g p*(p.1*g.F p) = V g p := by
  rw [U,F_eq,V,exp_neg]
  field_simp

theorem time_row (d : Frame.Vector) (hd : d.o = 0) (i : Axis) :
    Along p (time p) (fun q => eval g q d i)
      (timeRow (rates g p) (eval g p d) i) := by
  have hv := (Weaver.Development.Tr p).mul (s.TU hp).neg.exp
  have hh := (Along.const p (time p) d.y).add ((s.TH hp).mul (Along.const _ _ d.b))
  cases i with
  | O =>
    apply ((TN s hp).mul (Along.const _ _ d.o)).eq
    simp [timeRow,eval,hd]
  | B =>
    apply ((TB s hp).mul (Along.const _ _ d.b)).eq
    simp only [timeRow,eval]
    change _ = (1-_)*_
    ring
  | Y =>
    apply (hv.mul hh).eq
    simp only [timeRow,eval,rates,form,V]
    have h := twist_rate s hp
    unfold V at h
    linear_combination d.b*h
  | X =>
    have hf := (Along.const p (time p) d.x).add ((s.TG hp).mul (Along.const _ _ d.b))
    apply ((s.TU hp).exp.mul (hf.add ((s.TA hp).mul hh))).eq
    simp only [timeRow,eval,rates,form,U]
    have h := ratio g p
    unfold U at h
    linear_combination g.u p*(d.y+g.H p*d.b)*h

theorem space_row (d : Frame.Vector) (hd : d.b = 0) (i : Axis) :
    Along p (side g p) (fun q => eval g q d i)
      (spaceRow (rates g p) 0 (eval g p d) i) := by
  cases i with
  | O =>
    apply ((XN s hp).mul (Along.const _ _ d.o)).eq
    simp only [spaceRow,eval]
    ring
  | B =>
    simp only [spaceRow,eval,hd,mul_zero]
    exact Along.const _ _ _
  | Y =>
    simp only [spaceRow,eval,hd,mul_zero,add_zero]
    apply (((Weaver.Development.Xr g p).mul (s.XU hp).neg.exp).mul (Along.const _ _ d.y)).eq
    simp only [rates,form,V]
    ring
  | X =>
    simp only [spaceRow,eval,hd,mul_zero,add_zero]
    apply ((s.XU hp).exp.mul
      ((Along.const _ _ d.x).add ((s.XA hp).mul (Along.const _ _ d.y)))).eq
    simp only [rates,form,U]
    have h := ratio g p
    unfold U at h
    linear_combination g.z p*d.y*h

end
end Tidal.Vacuum
