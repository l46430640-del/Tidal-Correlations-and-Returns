import Tidal.Mild.Growth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mild
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u x L s κ : ℝ}

theorem span_upper (ht : o.a ≤ t) (hh : 2*o.h t ≤ exp κ) :
    span o t ≤ o.T t+κ := by
  have hr := o.rpos ht
  have hh' := o.hpos ht
  rw [← mul_le_mul_iff_right₀ zero_lt_two,← exp_le_exp,span_eq ht,
    mul_add,exp_add,two_mul,two_mul,exp_add,exp_add,Orbit.T,exp_neg,exp_log hr,Orbit.amp]
  field_simp
  nlinarith only [o.e_lt ht, mul_self_le_mul_self (show 0 ≤ 2*o.h t by positivity) hh]
theorem width_upper (ht : o.a ≤ t) (hh : o.h t ≤ 1/2) : span o t ≤ o.T t := by
  simpa using span_upper (κ := 0) ht (by rw [exp_zero]; linarith)

/-- The comparison is valid in every orbit, including the exceptional ones. -/
theorem polynomial (o : Orbit) :
    ∃ c > 0, ∀ᶠ t in atTop, 0 < span o t ∧ span o t ≤ o.T t ∧
      c ≤ o.h t*span o t^2 ∧ c ≤ o.h t*o.T t^2 := by
  obtain ⟨c,hc,h⟩ := growth o
  refine ⟨c,hc,?_⟩
  filter_upwards [late o,h,o.h_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with t ht h' hh
  have he := width_upper ht.1 hh
  exact ⟨ht.2.pos,he,h',h'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.2.pos.le he 2) (o.hpos ht.1).le)⟩

theorem lower (o : Orbit) (hk : 0 < κ) :
    ∀ᶠ t in atTop, exp (-κ*o.T t) ≤ o.h t := by
  obtain ⟨c,hc,h⟩ := polynomial o
  have hz := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (o.T_atTop.const_mul_atTop hk)
  filter_upwards [h,hz.eventually_le_const (by positivity : 0 < κ^2*c)] with t ht hu
  apply le_of_mul_le_mul_left _ (by have := ht.1.trans_le ht.2.1; positivity : 0 < (κ*o.T t)^2)
  change (κ*o.T t)^2*exp (-(κ*o.T t)) ≤ _ at hu
  rw [← neg_mul] at hu
  exact hu.trans (by rw [mul_pow,mul_assoc,mul_comm (o.T t^2)]
                     exact mul_le_mul_of_nonneg_left ht.2.2.2 (sq_nonneg κ))

theorem log_limit (o : Orbit) : Tendsto (fun t => log (o.h t) / o.T t) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [lower o (half_pos he),o.T_atTop.eventually (eventually_gt_atTop 0),
    o.h_zero.eventually_le_const zero_lt_one,eventually_ge_atTop o.a] with t ht hu hv hs
  rw [← Real.le_log_iff_exp_le (o.hpos hs)] at ht
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hu,div_lt_iff₀ hu,
    abs_of_nonpos (Real.log_nonpos (o.hpos hs).le hv)]
  linarith only [ht,mul_pos he hu]

end
end Tidal.Mild
