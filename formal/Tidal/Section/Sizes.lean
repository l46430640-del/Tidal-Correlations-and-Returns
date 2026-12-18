import Tidal.Section.Density

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

/-! Absorb all fixed constants into powers once. -/

def weight (c C T : ℝ) := 4*C/c*log T^3

structure Large (c C T : ℝ) : Prop where
  time : 2 ≤ T
  logs : 2 ≤ log T
  unit : 6*log T^2 ≤ T
  exp : 2*T^2 ≤ Real.exp (T/2)
  speed : log T^3/c ≤ T
  margin : log T^9/c ≤ T
  lapse : 2*weight c C T ≤ T
  density : log T^30/c^10 ≤ T
  twist : C^10*log T^30 ≤ T

variable {c C T : ℝ} {x : State}

theorem eventually_large (c C : ℝ) : ∀ᶠ A in atTop, ∀ t ≥ A, Large c C t := by
  have hv : ∀ᶠ t in atTop, Large c C t := by
    filter_upwards [eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually
      (eventually_ge_atTop 2),Selection.log_dominated 2 6,dominates (by norm_num : (0:ℝ)<1/2) 2 2,
      Selection.log_dominated 3 (1/c),Selection.log_dominated 9 (1/c),Selection.log_dominated 3 (8*C/c),
      Selection.log_dominated 30 (1/c^10),Selection.log_dominated 30 (C^10)]
        with t ht hl hu he hs hm hv hn hφ
    refine ⟨ht,hl,hu,?_,?_,?_,?_,?_,hφ⟩
    · simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using he.le
    all_goals simp only [weight,div_eq_mul_inv] at hs hm hv hn ⊢
    · linarith only [hs]
    · linarith only [hm]
    · linarith only [hv]
    · linarith only [hn]
  obtain ⟨B,hB⟩ := eventually_atTop.1 hv
  filter_upwards [eventually_ge_atTop B] with A hA t ht using hB t (hA.trans ht)

theorem Large.power (h : Large c C T) (hc : 0 < c) :
    1 ≤ low c T*T^2 ∧ 1 ≤ low c T^10*T^11 ∧ 1 ≤ T*Section.margin c T := by
  have ht := zero_lt_one.trans (one_lt_two.trans_le h.time)
  have hl := log_pos (one_lt_two.trans_le h.time)
  have h1 := (div_le_iff₀ hc).mp h.speed
  have h2 := (div_le_iff₀ (pow_pos hc 10)).mp h.density
  have h3 := (div_le_iff₀ hc).mp h.margin
  unfold low Section.margin
  split_ands <;> field_simp <;> linarith only [h1,h2,h3]

theorem Density.sizes (h : Density c C x) (hc : 0 < c) (g : Large c C (x 0)) :
    x 0*State.h x ≤ C ∧ 8*State.h x ≤ x 0*n x ∧
    1 ≤ n x^10*(x 0)^11 ∧ (x 4)^10 ≤ (x 0)^11 := by
  have hp := zero_lt_one.trans (one_lt_two.trans_le h.time)
  have hl := log_pos (one_lt_two.trans_le h.time)
  refine ⟨(le_div_iff₀' hp).mp h.energy,?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left h.energy (by norm_num : (0:ℝ) ≤ 8)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left h.density hp.le))
    have hu := g.lapse
    unfold low
    unfold weight at hu
    field_simp at hu ⊢
    linarith only [hu]
  · exact (g.power hc).2.1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (low_pos hc h.time).le h.density 10) (by positivity))
  rw [← Even.pow_abs (by decide : Even 10)]
  refine (pow_le_pow_left₀ (abs_nonneg _) h.twist 10).trans ?_
  linarith only [mul_le_mul_of_nonneg_right g.twist (by positivity : 0 ≤ (x 0)^10)]

end
end Tidal.Section
