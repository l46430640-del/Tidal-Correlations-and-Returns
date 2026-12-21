import Tidal.ArealCost.Fields

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ArealCost
noncomputable section
open scoped NNReal

open Real Causal
open Turn (Orbit)
variable {o : Orbit} {s t C M A B : ℝ}

structure Bound (o : Orbit) (C M t : ℝ) : Prop where
  interior : o.T o.a < t
  time : 0 < t
  upper : t * energy o t ≤ C
  lower : 1 ≤ M*(t*density o t)
  light : exp (-t) ≤ density o t^2

def cost (o : Orbit) (t : ℝ) := a o t^2+b o t^2+D o t^2*(1+|P o t|)
def size (o : Orbit) (t : ℝ) := |P o t|+|a o t|+b o t+D o t

namespace Bound
variable (h : Bound o C M t)
include h

theorem positive : 0 < C ∧ 0 < M :=
  ⟨(mul_pos h.time (o.hpos (parameter_mem ..))).trans_le h.upper,
    pos_of_mul_pos_left (zero_lt_one.trans_le h.lower) (mul_pos h.time (pos o t)).le⟩

theorem ratio : energy o t/density o t ≤ C*M := by
  have hv : 0 < energy o t := o.hpos (parameter_mem ..)
  rw [div_le_iff₀ (pos ..)]
  linarith only [mul_le_mul_of_nonneg_left h.lower hv.le,
    mul_le_mul_of_nonneg_right h.upper (mul_pos h.positive.2 (pos o t)).le]

theorem wave : b o t^2 ≤ a o t^2+exp (-t) := by
  rw [difference h.interior.le,div_pow]
  exact add_le_add le_rfl ((div_le_iff₀ (pow_pos (pos o t) 2)).mpr
    (by rw [sq]; exact mul_le_mul_of_nonneg_left h.light (exp_pos _).le))

theorem amplitude : size o t ^ 2 ≤ 32*C*M := by
  have hh := h.ratio
  have hc := constraint o t
  have hl := h.wave
  have hb : exp (-t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr h.time.le)
  have ha := sq_nonneg (|P o t|-|a o t|)
  have hd := sq_nonneg (b o t-D o t)
  have hj := sq_nonneg (|P o t|+|a o t|-(b o t+D o t))
  unfold size
  nlinarith only [ha,hd,hj,hh,hc,hl,hb,sq_abs (P o t),sq_abs (a o t),
    sq_nonneg (P o t),sq_nonneg (D o t)]
end Bound

theorem continuous_cost (o : Orbit) : Continuous (cost o) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h := o.flow _ (parameter_mem o t)
  have hp := (parameter_cont o).continuousAt (x := t)
  have hn : ContinuousAt (density o) t := h.hn.continuousAt.comp hp
  have ha : ContinuousAt (a o) t :=
    ((h.hR.continuousAt.mul h.hs.sinh.continuousAt).comp hp).div hn (pos o t).ne'
  have hb : ContinuousAt (b o) t :=
    ((h.hR.continuousAt.mul h.hs.cosh.continuousAt).comp hp).div hn (pos o t).ne'
  have hd : ContinuousAt (D o) t :=
    (h.hφ.continuousAt.sqrt.comp hp).div hn (pos o t).ne'
  have hP : ContinuousAt (P o) t := (h.hp.continuousAt.comp hp).div hn (pos o t).ne'
  exact ((ha.pow 2).add (hb.pow 2)).add ((hd.pow 2).mul (continuousAt_const.add hP.abs))

end
end Tidal.ArealCost
