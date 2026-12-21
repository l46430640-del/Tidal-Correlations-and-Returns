import Tidal.ArealCost.Balance

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ArealCost
noncomputable section
open scoped NNReal

open Real Causal
open Turn (Orbit)
variable {o : Orbit} {s t C M A B : ℝ}

theorem endpoints (ha : Bound o C M A) (hb : Bound o C M B) (hle : A ≤ B) :
    potential o C M B - potential o C M A ≤ 9*C*M*(1+log (B/A)) := by
  obtain ⟨hc,hm⟩ := ha.positive
  have ht := ha.time
  have hu := hb.time
  have hn := pos o A
  have hh : 0 < energy o B := o.hpos (parameter_mem ..)
  have h1 := (one_le_div hn).mpr (lapse o A) |>.trans ha.ratio
  have hl := log_nonneg ((one_le_div ht).mpr hle)
  rw [log_div hu.ne' ht.ne'] at hl ⊢
  unfold potential
  have hf : 4*C/(B*density o B) ≤ 4*C*M := by
    simpa only [← mul_div_assoc,mul_one] using
      mul_le_mul_of_nonneg_left hb.density_fee (show 0 ≤ 4*C by positivity)
  linarith only [h1,hf,exp_le_one_iff.mpr (neg_nonpos.mpr ht.le),exp_pos (-B),
    mul_le_mul_of_nonneg_right ha.upper hm.le,show 0 < M*(B*energy o B) by positivity,
    show 0 < 4*C/(A*density o A) by positivity,mul_nonneg (mul_pos hc hm).le hl]

theorem integral (hle : A ≤ B) (h : ∀ t ∈ Icc A B, Bound o C M t) :
    (∫ t in A..B, cost o t) ≤ 9*C*M*(1+log (B/A)) := by
  refine le_trans ?_ (endpoints (h A (left_mem_Icc.mpr hle)) (h B (right_mem_Icc.mpr hle)) hle)
  exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hle
    (fun t ht => (derivative (h t ht)).continuousAt.continuousWithinAt)
    (g' := rate o C M) (fun t ht => (derivative (h t (Ioo_subset_Icc_self ht))).hasDerivWithinAt)
    ((continuous_cost o).integrableOn_Icc) (fun t ht => (h t (Ioo_subset_Icc_self ht)).rate_bound)

theorem bound_of_rough (ht : o.T o.a < t) (hb : t ≤ B)
    (he : 64*t^8 ≤ exp t) (h : Flux.Rough C (Turn.State.chart o (parameter o t))) :
    Bound o (4*C) (8*log B^3) t := by
  have hv : 1 < o.T (parameter o t) := h.time
  have hh := h.energy
  have hn := h.density
  have hu := (Exposure.ratio (parameter_mem ..) h).2
  rw [Flux.chart_h (parameter_mem ..)] at hh
  rw [Flux.chart_n (parameter_mem ..)] at hn
  change energy o t ≤ 4*C/o.T (parameter o t) at hh
  change 1/(8*o.T (parameter o t)*log (o.T (parameter o t))^3) ≤ density o t at hn
  rw [parameter_eq ht.le] at hv hh hn hu
  have hp := zero_lt_one.trans hv
  have hl := log_pos hv
  have hm := pos o t
  refine ⟨ht,hp,by rw [mul_comm]; exact (le_div_iff₀ hp).mp hh,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)] at hn
    linarith only [hn,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le (log_le_log hp hb) 3)
      (mul_pos hp hm).le]
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  change 1 ≤ 8*t^4*density o t at hu
  linarith only [one_le_pow₀ (n := 2) hu,
    mul_le_mul_of_nonneg_left he (sq_nonneg (density o t))]

theorem area (hle : A ≤ B) (ha : o.T o.a < A)
    (hA : ∀ t ≥ A, 64*t^8 ≤ exp t)
    (h : ∀ t ∈ Icc A B, Flux.Rough C (Turn.State.chart o (parameter o t))) :
    (∀ t ∈ Icc A B, size o t^2 ≤ 1024*C*log B^3) ∧
    (∫ t in A..B, cost o t) ≤ 288*C*log B^3*(1+log (B/A)) := by
  have hb (t : ℝ) (ht : t ∈ Icc A B) :=
    bound_of_rough (ha.trans_le ht.1) ht.2 (hA t ht.1) (h t ht)
  exact ⟨fun t ht => (hb t ht).amplitude.trans_eq (by ring),
    (integral hle hb).trans_eq (by ring)⟩

end
end Tidal.ArealCost
