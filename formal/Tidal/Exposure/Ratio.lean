import Tidal.Exposure.Variation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Exposure
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse Landing
variable {o : Orbit} {a : Train} {s t u v A C r κ : ℝ} {i : ℕ}
  {j : ℕ → ℕ} {x y : ℕ → ℝ}

def Regular (o : Orbit) := ∃ C, ∀ᶠ t in atTop, Flux.Rough C (State.chart o t)

theorem ratio (ht : o.a ≤ t) (h : Flux.Rough C (State.chart o t)) :
    o.h t / o.n t ≤ 32*C*log (o.T t)^3 ∧ 1 ≤ 8*o.T t^4*o.n t := by
  have hu : 1 < o.T t := h.time
  have he := h.energy
  have hn := h.density
  rw [Flux.chart_h ht] at he
  rw [Flux.chart_n ht] at hn
  change o.h t ≤ 4*C/o.T t at he
  change 1/(8*o.T t*log (o.T t)^3) ≤ o.n t at hn
  have hp := log_pos hu
  have hx : 0 < o.T t := zero_lt_one.trans hu
  rw [le_div_iff₀ hx] at he
  rw [div_le_iff₀ (by positivity)] at hn
  constructor
  · rw [div_le_iff₀ (o.npos ht)]
    have hm := mul_le_mul_of_nonneg_left hn (o.hpos ht).le
    have hc := mul_le_mul_of_nonneg_right he
      (show 0 ≤ 8 * log (o.T t)^3 * o.n t from by have := o.npos ht; positivity)
    linarith only [hm,hc]
  · have hl := pow_le_pow_left₀ hp.le (show log (o.T t) ≤ o.T t by
      linarith only [log_le_sub_one_of_pos hx]) 3
    linarith only [hn,mul_le_mul_of_nonneg_right hl
      (show 0 ≤ 8*o.T t*o.n t by have := o.npos ht; positivity)]

namespace Regular
variable (h : Regular o)
include h

theorem eventual :
    ∀ᶠ u in atTop, o.a ≤ u ∧ 8 ≤ o.T u ∧ 1 ≤ log (o.T u) ∧
      o.h u/o.n u ≤ log (o.T u)^4 ∧ -(5*log (o.T u)) ≤ log (o.n u) ∧
      o.R u ≤ o.n u := by
  obtain ⟨C,hC⟩ := h
  filter_upwards [hC,eventually_ge_atTop o.a,o.T_atTop.eventually (eventually_ge_atTop 8),
    (tendsto_log_atTop.comp o.T_atTop).eventually (eventually_ge_atTop (max 1 (32*C))),
    o.T_atTop.eventually (dominates one_pos 4 8)] with u hu ha ht hl he
  obtain ⟨h₁,h₂⟩ := ratio ha hu
  obtain ⟨hp,hc⟩ := max_le_iff.mp hl
  change 1 ≤ log (o.T u) at hp
  have hn := o.npos ha
  have hv : 0 < o.T u := by linarith
  refine ⟨ha,ht,hp,h₁.trans ?_,?_,?_⟩
  · rw [pow_succ' (log (o.T u)) 3]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · rw [← exp_le_exp,exp_log hn,exp_neg,show (5:ℝ) = (5:ℕ) by norm_num,
      exp_nat_mul,exp_log hv,inv_eq_one_div,div_le_iff₀ (by positivity)]
    linarith only [h₂,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ o.T u^4 * o.n u)]
  · rw [← o.area_eq ha,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    rw [one_mul] at he
    linarith only [h₂,mul_le_mul_of_nonneg_right he.le hn.le]

theorem light : ∃ B : ℝ, 1 ≤ B ∧ ∀ t ≥ o.a, o.R t/o.n t ≤ B := by
  obtain ⟨u,hu⟩ := eventually_atTop.1 h.eventual
  have ha := (hu u le_rfl).1
  refine ⟨max 1 (o.R o.a / o.n u),le_max_left _ _,fun t ht => ?_⟩
  rcases le_total u t with e|e
  · exact ((div_le_one (o.npos ht)).mpr (hu t e).2.2.2.2.2).trans (le_max_left _ _)
  · exact (div_le_div₀ (o.rpos le_rfl).le (o.R_le le_rfl ht) (o.npos ha)
      (o.n_le ht e)).trans (le_max_right _ _)

theorem envelope : ∀ᶠ t in atTop, ∀ u ∈ Icc o.a t, o.h u/o.n u ≤ log (o.T t)^4 := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 h.eventual
  have ha := (hs s le_rfl).1
  filter_upwards [((tendsto_log_atTop.comp o.T_atTop).eventually
    (eventually_ge_atTop (max 1 (o.h o.a / o.n s))))] with t ht u hu
  rcases le_total s u with e|e
  · have hm := hs _ e
    exact hm.2.2.2.1.trans (pow_le_pow_left₀ (zero_le_one.trans hm.2.2.1)
      (log_le_log (by linarith [hm.2.1]) (o.T_le hu.1 hu.2)) _)
  obtain ⟨hl,hb⟩ := max_le_iff.mp ht
  exact (div_le_div₀ (o.hpos le_rfl).le (o.h_le le_rfl hu.1) (o.npos ha)
    (o.n_le hu.1 e)).trans (hb.trans (le_self_pow₀ hl (by decide : (4:ℕ) ≠ 0)))

end Regular

end
end Tidal.Exposure
