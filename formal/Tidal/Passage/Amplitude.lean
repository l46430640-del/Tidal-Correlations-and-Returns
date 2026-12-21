import Tidal.Passage.Axial
import Tidal.Passage.Reading

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i : ℕ} {t θ : ℝ} {o : Orbit}

def acceleration (o : Orbit) (t θ : ℝ) :=
  deriv (axial o θ) t/tr (pose o t θ).rates

def curvature (o : Orbit) (t θ : ℝ) :=
  √(2/3*Optics.electric (observation o t θ))/(tr (pose o t θ).rates/lapse o t θ)^2

theorem length_at_peak (hh : tilt (o.s t) θ = 0) :
    U o t θ^4-1 = sinh (o.s t)^2 := by
  have hu : U o t θ^2 = cosh (o.s t) := by
    rw [U,div_pow,one_pow,root_sq,cone_inverse,hh,zero_mul,sub_zero]
  rw [show 4 = 2*2 from rfl,pow_mul,hu,cosh_sq]
  ring

theorem curvature_gap (ht : o.a ≤ t) (hh : tilt (o.s t) θ = 0) :
    curvature o t θ-acceleration o t θ = o.R t^2*(U o t θ^4-1)/(2*o.h t^2) := by
  rw [curvature,acceleration,reading ht hh,(axial_rate ht hh).2.2,length_at_peak hh,← sub_div,
    Orbit.e,add_sub_cancel_left,Orbit.j,mul_pow]

theorem equator (ht : o.a ≤ t) (hh : tilt (o.s t) θ = 0) (hy : U o t θ^4 = 1) :
    (3*Optics.balance (observation o t θ)+1)*curvature o t θ-2 = 2*o.R t^2/o.h t^2 := by
  have hz : sinh (o.s t) = 0 := by
    have h := length_at_peak hh
    rw [hy,sub_self] at h
    exact sq_eq_zero_iff.mp h.symm
  have hj : o.j t = 0 := by rw [Orbit.j,hz,mul_zero]
  have hw : Rigidity.wall o t^2 = o.R t^2 := by
    simp [Rigidity.wall,mul_pow,cosh_sq,hz]
  have he := Surge.positive ht
  have hp := o.hpos ht
  rw [curvature,reading ht hh,(peak_balance ht hh).2,Rigidity.a₀,Rigidity.evenPart,hj,hw]
  field_simp
  ring

/-- Recover Δ² from length, axial acceleration and the two normal tidal powers.
At the equator the acceleration coincides with the normalized electric reading. -/
def measuredAmplitude (u A C r : ℝ) :=
  if u^4 = 1 then 4*C/((3*r+1)*C-2) else (u^4-1)*C/(C-A)

theorem recover_amplitude (ht : o.a ≤ t) (hh : tilt (o.s t) θ = 0) :
    measuredAmplitude (U o t θ) (acceleration o t θ) (curvature o t θ)
      (Optics.balance (observation o t θ)) = o.amp t := by
  have hp := o.hpos ht
  have hr := o.rpos ht
  unfold measuredAmplitude Orbit.amp
  split
  · next hy =>
      rw [equator ht hh hy,curvature,reading ht hh]
      field_simp
      ring
  · next hy =>
      have hn := sub_ne_zero.mpr hy
      rw [curvature_gap ht hh,curvature,reading ht hh]
      field_simp

theorem amplitude_rate (ht : o.a ≤ t) (hh : tilt (o.s t) θ = 0) :
    HasDerivAt (fun v => log (o.amp v)/2)
      (o.n t*(acceleration o t θ/curvature o t θ)) t := by
  have he := Surge.positive ht
  have hp := o.hpos ht
  have hr := o.rpos ht
  apply (((o.damp ht).log (o.amp_pos ht).ne').div_const 2).congr_deriv
  rw [acceleration,(axial_rate ht hh).2.2,curvature,reading ht hh,Orbit.amp]
  field_simp

end
end Tidal.Passage
