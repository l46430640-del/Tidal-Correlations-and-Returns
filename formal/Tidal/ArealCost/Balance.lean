import Tidal.ArealCost.Slab

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ArealCost
noncomputable section
open scoped NNReal

open Real Causal
open Turn (Orbit)
variable {o : Orbit} {s t C M A B : ℝ}

def potential (o : Orbit) (C M t : ℝ) :=
  -4*M*(t*energy o t)+4*C/(t*density o t)+8*C*M*log t-exp (-t)

def rate (o : Orbit) (C M t : ℝ) :=
  2*M*(t*density o t)*a o t^2 + 2*(C/(t*density o t))*D o t^2 + exp (-t)
    + (4*C*M/t-4*M*energy o t) + (4*C*M/t-4*C/(t*density o t)/t)

theorem derivative (h : Bound o C M t) :
    HasDerivAt (potential o C M) (rate o C M t) t := by
  have ht := h.time
  have hn := pos o t
  have hu := hasDerivAt_id' t
  have hh := (hu.mul (denergy h.interior)).const_mul (-4*M)
  have hl := (hasDerivAt_const t (4*C)).div (hu.mul (ddensity h.interior)) (mul_pos ht hn).ne'
  have hm := (Real.hasDerivAt_log ht.ne').const_mul (8*C*M)
  convert! (((hh.add hl).add hm).sub hu.neg.exp) using 1
  simp only [rate,Pi.mul_apply,Pi.neg_apply]
  field_simp
  ring

namespace Bound
variable (h : Bound o C M t)
include h

theorem density_fee : 1/(t*density o t) ≤ M :=
  (div_le_iff₀ (mul_pos h.time (pos ..))).mpr h.lower

theorem pressure : 1+|P o t| ≤ 2*(C/(t*density o t)) := by
  apply (speed o t).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ h.time).mpr (by rw [mul_comm]; exact h.upper))
    (pos ..).le

theorem rate_bound : cost o t ≤ rate o C M t := by
  obtain ⟨hc,hm⟩ := h.positive
  have he : 4*M*energy o t ≤ 4*C*M/t := by
    rw [le_div_iff₀ h.time]
    linarith only [mul_le_mul_of_nonneg_right h.upper hm.le]
  have hn : 4*C/(t*density o t)/t ≤ 4*C*M/t := by
    apply div_le_div_of_nonneg_right _ h.time.le
    simpa only [← mul_div_assoc,mul_one] using
      mul_le_mul_of_nonneg_left h.density_fee (show 0 ≤ 4*C by positivity)
  unfold cost rate
  linarith only [he,hn,h.wave,mul_le_mul_of_nonneg_right h.lower (sq_nonneg (a o t)),
    mul_le_mul_of_nonneg_left h.pressure (sq_nonneg (D o t))]

end Bound

end
end Tidal.ArealCost
