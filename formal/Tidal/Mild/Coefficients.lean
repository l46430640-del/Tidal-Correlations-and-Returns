import Tidal.Mild.Cut

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mild
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u x L s κ : ℝ}

structure Large (L : ℝ) : Prop where
  one : 1 ≤ L
  high : 4 ≤ log L
  slow : 32*log L ≤ L

theorem large_atTop : ∀ᶠ x in atTop, Large x := by
  have hr := (isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul 32
  rw [mul_zero] at hr
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    hr.eventually_le_const zero_lt_one] with t hl hm hu
  exact ⟨hl,hm,(div_le_one (zero_lt_one.trans_le hl)).mp ((mul_div_assoc ..).trans_le hu)⟩

theorem late (o : Orbit) : ∀ᶠ t in atTop, o.a ≤ t ∧ Large (span o t) :=
  (eventually_ge_atTop o.a).and ((divergent o).eventually large_atTop)

def A (L : ℝ) := 2*L*(L-4*log L)
def B (L : ℝ) := L-3*log L
def D (L : ℝ) := 1-3/L
def slope (L : ℝ) := L-2*log L-2

namespace Large
variable (h : Large L)
include h

theorem pos : 0 < L := zero_lt_one.trans_le h.one
theorem long : 4 ≤ L := by linarith only [h.slow,h.high]
theorem bounds : 7/4*L^2 ≤ A L ∧ A L ≤ 2*L^2 := by
  unfold A
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left h.slow h.pos.le,
    mul_nonneg h.pos.le (show 0 ≤ log L by linarith only [h.high])]
theorem half : L/2 ≤ B L := by unfold B; linarith only [h.slow,h.high]
theorem bpos : 0 < B L := (half_pos h.pos).trans_le h.half
theorem smaller : B L ≤ L := by unfold B; linarith only [h.high]
theorem steep : 3*L/4 ≤ slope L := by unfold slope; linarith only [h.slow,h.high]
theorem dpos : 0 ≤ D L := sub_nonneg.mpr ((div_le_one h.pos).mpr (by linarith only [h.long]))

theorem reserve (hs : |s| ≤ L+1) : D L*s^2 ≤ L^2 ∧ |D L*s| ≤ L ∧ |B L*s| ≤ L^2 := by
  have hl := h.pos
  rw [abs_mul,abs_of_nonneg h.dpos,abs_mul,abs_of_pos h.bpos]
  refine ⟨(mul_le_mul_of_nonneg_left (show s^2 ≤ (L+1)^2 by
    rw [← sq_abs s]; gcongr) h.dpos).trans ?_,(mul_le_mul_of_nonneg_left hs h.dpos).trans ?_,
      (mul_le_mul_of_nonneg_left hs h.bpos.le).trans ?_⟩
  · unfold D
    field_simp
    nlinarith
  · unfold D
    field_simp
    linarith
  unfold B
  linarith only [mul_le_mul_of_nonneg_right h.high hl.le,h.high,hl]

end Large

end
end Tidal.Mild
