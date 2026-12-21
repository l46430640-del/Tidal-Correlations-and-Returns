import Tidal.Still.Spend

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
def cost (o : Orbit) (t : ℝ) := spend o t + o.n t*(o.R t/o.h t)
def reserve (o : Orbit) (t : ℝ) := 3*allowance o t + o.R t/o.h t

theorem allowance_ratio (ht : o.a ≤ t) :
    ∃ v, HasDerivAt (fun t => o.R t/o.h t) v t ∧
    v ≤ spend o t/2-o.n t*(o.R t/o.h t) := by
  have hh := o.hpos ht
  have he : o.j t^2 ≤ o.e t := le_add_of_nonneg_left (sq_nonneg _)
  have hf := mul_le_mul (wide ht) he (sq_nonneg _) (positive ht).le
  refine ⟨_,(o.flow _ ht).hR.div (o.dh ht) hh.ne',?_⟩
  unfold spend
  field_simp at hf ⊢
  linarith only [hf]

theorem dreserve (ht : o.a ≤ t) :
    ∃ v, HasDerivAt (reserve o) v t ∧ v ≤ -cost o t := by
  obtain ⟨_,hd,hh⟩ := dallowance ht
  obtain ⟨_,hu,h⟩ := allowance_ratio ht
  refine ⟨_,(hd.const_mul 3).add hu,?_⟩
  unfold cost
  linarith only [hh,h]

theorem limit (ht : o.a ≤ t) :
    0 < reserve o t ∧ reserve o t ≤ 25*width o t := by
  obtain ⟨hl,hh⟩ := bounds ht
  unfold reserve
  constructor <;> linarith only [hl,hh,wide ht,positive ht,div_pos (o.rpos ht) (o.hpos ht)]

theorem tends (o : Orbit) : Tendsto (reserve o) atTop (𝓝 0) := by
  have h := (vanishes o).const_mul 25
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((eventually_ge_atTop o.a).mono fun _ ht => (limit ht).1.le)
    ((eventually_ge_atTop o.a).mono fun _ ht => (limit ht).2)

theorem spend_le (ht : o.a ≤ t) : spend o t ≤ cost o t :=
  le_add_of_nonneg_right (mul_pos (o.npos ht) (div_pos (o.rpos ht) (o.hpos ht))).le

theorem cost_pos (ht : o.a ≤ t) : 0 < cost o t :=
  (spend_pos ht).trans_le (spend_le ht)

end
end Tidal.Still
