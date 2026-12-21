import Tidal.Still.Late

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
variable {D : ℝ → ℝ} {B : ℝ}

def normalized (o : Orbit) (D : ℝ → ℝ) (K t : ℝ) :=
  exp (-K*reserve o t)*(D t/width o t)

theorem amplified (ht : o.a ≤ t) (hK : 0 ≤ K) (hD : 0 ≤ D t)
    (hd : ∃ v, HasDerivAt D v t ∧ -(gain o t + K*cost o t)*D t ≤ v) :
    ∃ v, HasDerivAt (normalized o D K) v t ∧ 0 ≤ v := by
  obtain ⟨v,hv,hi⟩ := hd
  obtain ⟨w,hw,hj⟩ := dreserve ht
  have hp := positive ht
  have he := exp_pos (-K*reserve o t)
  refine ⟨_,((hw.const_mul (-K)).exp).mul (hv.div (dw ht) hp.ne'),?_⟩
  have hh : 0 ≤ -K*w*D t+v+gain o t*D t := by
    linarith only [hi,mul_le_mul_of_nonneg_right hj (mul_nonneg hK hD)]
  rw [show exp (-K*reserve o t)*(-K*w)*(D t/width o t) +
      exp (-K*reserve o t)*((v*width o t-D t*(-gain o t*width o t))/width o t^2) =
      exp (-K*reserve o t)*(-K*w*D t+v+gain o t*D t)/width o t by field_simp; ring]
  exact div_nonneg (mul_nonneg he.le hh) hp.le

theorem final_zero (h : ∀ᶠ t in atTop, 0 ≤ D t ∧ D t ≤ B*width o t^2) (K : ℝ) :
    Tendsto (normalized o D K) atTop (𝓝 0) := by
  have hb := (vanishes o).const_mul B
  rw [mul_zero] at hb
  have hd : Tendsto (fun t => D t/width o t) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    · filter_upwards [h,eventually_ge_atTop o.a] with t hh ht
      exact div_nonneg hh.1 (positive ht).le
    filter_upwards [h,eventually_ge_atTop o.a] with t hh ht
    rw [div_le_iff₀ (positive ht)]
    linarith only [hh.2]
  have he := ((continuous_exp.tendsto _).comp ((tends o).const_mul (-K))).mul hd
  rw [mul_zero] at he
  exact he

theorem rigid (hK : 0 ≤ K)
    (h : ∀ᶠ t in atTop, 0 ≤ D t ∧ D t ≤ B*width o t^2)
    (hd : ∀ᶠ t in atTop, ∃ v, HasDerivAt D v t ∧ -(gain o t+K*cost o t)*D t ≤ v) :
    ∀ᶠ t in atTop, D t ≤ 0 := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp ((eventually_ge_atTop o.a).and (h.and hd))
  filter_upwards [eventually_ge_atTop s] with t ht
  have he : normalized o D K t ≤ 0 := by
    apply ge_of_tendsto (final_zero h K)
    filter_upwards [eventually_ge_atTop t] with u hu
    have hi : MonotoneOn (normalized o D K) (Icc t u) := by
      apply Turn.increasing
      intro v hv
      obtain ⟨hx,hg,hh⟩ := hs v (ht.trans hv.1)
      exact amplified hx hK hg.1 hh
    exact hi (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  have hi := nonpos_of_mul_nonpos_right he (exp_pos _)
  simpa only [zero_mul] using (div_le_iff₀ (positive (hs t ht).1)).mp hi

end
end Tidal.Still
