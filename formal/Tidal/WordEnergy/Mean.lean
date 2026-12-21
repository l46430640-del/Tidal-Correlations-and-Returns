import Tidal.WordEnergy.Linear

open Set Filter Topology Metric MeasureTheory
namespace Tidal.WordEnergy
noncomputable section
open scoped NNReal

open Real BianchiIX Entropy
open scoped ENNReal
variable {x y t z : ℝ} {k i m : ℕ}


namespace Line
variable (D E : Line)

theorem square_bounds (hy : y ∈ Icc (0:ℝ) 1) :
    (1+y^2)/2 ≤ D.mass D y ∧ D.mass D y ≤ 1+y^2 := by
  have hq := D.pos
  have hp := D.nonneg
  have ho := D.order
  have h := mul_pos hq (add_pos_of_pos_of_nonneg hq hp)
  rw [square,atPoint,le_div_iff₀ h,div_le_iff₀ h]
  constructor
  · linarith only [mul_nonneg (mul_nonneg hq.le (sub_nonneg.mpr ho))
      (show 0 ≤ 1-y^2 by nlinarith [hy.1,hy.2]),
      mul_nonneg (mul_nonneg (mul_nonneg hq.le hp) hy.1)
        (show 0 ≤ 2-y by linarith [hy.2]),sq_nonneg (D.p*y)]
  linarith only [mul_nonneg (mul_nonneg hq.le hp) (sq_nonneg (1-y)),
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp ho 2)) (sq_nonneg y)]

theorem sandwich (hy : 0 ≤ y) (ht : 0 ≤ t) :
    (D.middle E hy).factor (D.middle E hy) y t ≤ D.factor E y t ∧
    D.factor E y t + D.factor E y t ≤ D.factor D y t + E.factor E y t := by
  have hd := D.positive ht
  have he := E.positive ht
  have hu := D.positive hy
  have hv := E.positive hy
  simp only [factor,middle_at]
  constructor
  · field_simp
    nlinarith only [sq_nonneg (E.atPoint y*D.atPoint t-D.atPoint y*E.atPoint t)]
  field_simp
  nlinarith only [sq_nonneg (E.atPoint y*D.atPoint t-D.atPoint y*E.atPoint t)]

theorem bounds (hy : y ∈ Icc (0:ℝ) 1) :
    (1+y^2)/2 ≤ D.mass E y ∧ D.mass E y ≤ 1+y^2 := by
  let hl := D.middle E hy.1
  constructor
  · refine (hl.square_bounds hy).1.trans ?_
    exact setIntegral_mono_on (hl.integrable hl y) (D.integrable E y)
      measurableSet_Ioo fun _ ht => (D.sandwich E hy.1 ht.1.le).1
  have hv := setIntegral_mono_on ((D.integrable E y).add (D.integrable E y))
    ((D.integrable D y).add (E.integrable E y)) measurableSet_Ioo
    fun _ ht => (D.sandwich E hy.1 ht.1.le).2
  simp only [Pi.add_apply] at hv
  rw [integral_add (D.integrable E y) (D.integrable E y),
    integral_add (D.integrable D y) (E.integrable E y)] at hv
  change D.mass E y + D.mass E y ≤ D.mass D y + E.mass E y at hv
  linarith only [hv,(D.square_bounds hy).2,(E.square_bounds hy).2]

end Line

end
end Tidal.WordEnergy
