import Tidal.Disk.Clock

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

open Real
namespace Clock

def cost (c : Clock) (r t : ℝ) := c.rate t / √(c.gap r t)

def slopeCost (c : Clock) (r t : ℝ) := c.cost r t / c.gap r t

variable {c : Clock} {r t : ℝ}

theorem cost_nonneg (c : Clock) (r t : ℝ) : 0 ≤ c.cost r t :=
  div_nonneg (c.nonneg t) (sqrt_nonneg _)

private theorem smooth_sqrt : ContDiffOn ℝ 1 (fun x => √x) (Ioi (0:ℝ)) :=
  contDiffOn_id.sqrt (fun _ h => (mem_Ioi.mp h).ne')

private theorem root_ne : ∀ x ∈ Ioi (0:ℝ), √x ≠ 0 :=
  fun _ hx => (sqrt_pos.2 hx).ne'

theorem integrate_cost (h : 0 < c.gap r t) :
    IntegrableOn (c.cost r) (Ioi t) ∧
    (∫ s in Ioi t, c.cost r s) = 2 * √r - 2 * √(c.gap r t) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y => 2 * √y) (√x)⁻¹ x := by
    convert! (hasDerivAt_sqrt hx.ne').const_mul 2 using 1
    field_simp
  simpa only [cost, div_eq_mul_inv] using! substitute h (contDiffOn_const.mul smooth_sqrt)
    (smooth_sqrt.continuousOn.inv₀ root_ne) hd

theorem integrate_slopeCost (h : 0 < c.gap r t) :
    IntegrableOn (c.slopeCost r) (Ioi t) ∧
    (∫ s in Ioi t, c.slopeCost r s) = 2 / √(c.gap r t) - 2 / √r := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y => -(2 / √y)) ((√x)⁻¹ / x) x := by
    have hp := sqrt_pos.2 hx
    convert! ((hasDerivAt_const x (2:ℝ)).div (hasDerivAt_sqrt hx.ne') hp.ne').neg using 1
    simp only [zero_mul, zero_sub, neg_div, neg_neg, sq_sqrt hx.le]
    field_simp
  have he := substitute h (contDiffOn_const.div smooth_sqrt root_ne).neg
    ((smooth_sqrt.continuousOn.inv₀ root_ne).div continuousOn_id
      (fun _ hx => (mem_Ioi.mp hx).ne')) hd
  unfold slopeCost cost
  simpa only [Pi.div_apply, Pi.inv_apply, Pi.neg_apply, id_eq, neg_sub_neg, div_eq_mul_inv,
    Pi.mul_apply, mul_assoc] using! he

theorem cost_bound (h : 0 < c.gap r t) (hr : r ≤ 1) :
    (∫ s in Ioi t, c.cost r s) ≤ 2 := by
  rw [(integrate_cost h).2]
  linarith [sqrt_le_sqrt hr, sqrt_one, sqrt_nonneg (c.gap r t)]

theorem slopeCost_bound (h : 0 < c.gap r t) :
    (∫ s in Ioi t, c.slopeCost r s) ≤ 2 / √(c.gap r t) := by
  rw [(integrate_slopeCost h).2]
  exact sub_le_self _ (by positivity)

end Clock

end
end Tidal.Disk
