import Tidal.Passage.Integral
import Tidal.Passage.Peaks

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

def axial (o : Orbit) (θ t : ℝ) := o.p t*tilt (o.s t) θ/gain o θ t

theorem rate_eq (o : Orbit) (t θ : ℝ) : 2*tr (pose o t θ).rates = gain o θ t := by
  simp only [tr,pose,Polar.rates,gain,gate]; ring

theorem rate_pos (ht : o.a ≤ t) (θ : ℝ) : 0 < tr (pose o t θ).rates :=
  pos_of_mul_pos_right ((rate_eq o t θ).trans_gt (gain_pos ht θ)) two_pos.le

theorem axial_rate (ht : o.a ≤ t) (hh : tilt (o.s t) θ = 0) :
    axial o θ t = 0 ∧ HasDerivAt (axial o θ) (o.p t^2/(2*o.h t)) t ∧
    deriv (axial o θ) t/tr (pose o t θ).rates = o.p t^2/(2*o.h t^2) := by
  have hc := o.flow t ht
  have hg := gain_pos ht θ
  have hz : spin (o.s t) θ^2 = 1 := by simpa [hh] using angle_unit (o.s t) θ
  have hh' := o.hpos ht
  have hd := hc.hp.mul (dtilt hc.hs (hasDerivAt_const t θ))
  have hf : HasDerivAt (axial o θ) (o.p t^2/(2*o.h t)) t := by
    convert! hd.div (((o.dh ht).const_mul 2).sub hd) hg.ne' using 1
    simp only [Pi.mul_apply,Pi.sub_apply,hh,hz]
    field_simp
    ring
  refine ⟨by simp [axial,hh],hf,?_⟩
  rw [hf.deriv]
  simp only [tr,pose,Polar.rates,hh,mul_zero,zero_div,add_zero]
  field_simp

theorem reading (ht : o.a ≤ t) (hh : tilt (o.s t) θ = 0) :
    √(2/3*Optics.electric (observation o t θ))/(tr (pose o t θ).rates/lapse o t θ)^2 =
      o.e t/(2*o.h t^2) := by
  have hm := (peak_powers ht hh).1
  have hl := lapse_pos ht θ
  have he : 0 ≤ o.e t := by unfold Orbit.e; positivity
  have hh' := o.hpos ht
  have hu : 2/3*Optics.electric (observation o t θ) = (o.e t/(2*lapse o t θ^2))^2 := by
    field_simp
    linarith only [hm]
  rw [hu,sqrt_sq (by positivity)]
  simp only [tr,pose,Polar.rates,hh,mul_zero,zero_div,add_zero]
  field_simp

end
end Tidal.Passage
