import Tidal.Still.Pitch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
def spend (o : Orbit) (t : ℝ) := width o t*(o.e t/o.h t)
def allowance (o : Orbit) (t : ℝ) := width o t*(7+slope o t)

theorem spend_pos (ht : o.a ≤ t) : 0 < spend o t :=
  mul_pos (positive ht) (div_pos (active ht) (o.hpos ht))

theorem gain_nonneg (ht : o.a ≤ t) : 0 ≤ gain o t :=
  div_nonneg (mul_nonneg (o.npos ht).le (sq_nonneg _)) (active ht).le

theorem dslope_gain (ht : o.a ≤ t) :
    ∃ v, HasDerivAt (slope o) v t ∧
    v - gain o t*(7+slope o t) ≤ -(o.e t/o.h t)/2 := by
  obtain ⟨v,hv,h⟩ := dslope ht
  have he : o.p t^2/o.h t ≤ 4*gain o t := (div_le_iff₀ (o.hpos ht)).mpr (cost_aux ht)
  refine ⟨v,hv,?_⟩
  unfold Orbit.e
  simp only [sub_div,add_div,div_right_comm (o.j t^2) 2 (o.h t)] at h ⊢
  linarith only [h,he,mul_le_mul_of_nonneg_left (abs_le.mp (unit ht)).1 (gain_nonneg ht)]

theorem dallowance (ht : o.a ≤ t) :
    ∃ v, HasDerivAt (allowance o) v t ∧ v ≤ -spend o t/2 := by
  obtain ⟨v,hv,h⟩ := dslope_gain ht
  refine ⟨_,(dw ht).mul (hv.const_add 7),?_⟩
  unfold spend
  linarith only [mul_le_mul_of_nonneg_left h (positive ht).le]

theorem bounds (ht : o.a ≤ t) :
    6*width o t ≤ allowance o t ∧ allowance o t ≤ 8*width o t := by
  obtain ⟨h1,h2⟩ := abs_le.mp (unit ht)
  have hd := (positive ht).le
  unfold allowance
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h1 hd,mul_le_mul_of_nonneg_left h2 hd]

end
end Tidal.Still
