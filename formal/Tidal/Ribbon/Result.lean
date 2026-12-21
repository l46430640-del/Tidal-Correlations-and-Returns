import Tidal.Ribbon.Entry

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ribbon
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave
open scoped ENNReal
variable {C L a b d δ t s u T r A p : ℝ} {x y z : State} {U : Set State}
  {v w : Screen} {D : Datum} {K : Set Datum} {m : ℕ}
open HorizonGap Landing Reduced Quadrature
variable {o : Orbit} {κ ℓ θ c P B η γ : ℝ} {g G : World}

/-- The matched vertical solution and the radial model have these bounds
for all choices of physical slice, shift, phase and later area. -/
def Close (B γ T : ℝ) (D : Datum) : Prop :=
  ∃ o : Orbit, o.a = 0 ∧ State.chart o 0 = launch T D ∧
    ∀ {κ c θ ℓ P} {g G : World}, Twin o κ P g → Radial o κ c θ ℓ G →
      IntegrableOn (rays G) (Ioi (clock o κ o.a)) ∧
      ∀ t ≥ clock o κ o.a, lightLeft G t-lightLeft g t ∈
        Ioc 0 (B*exp (-clock o κ o.a)*exp (-γ*T))

theorem close (h : Bounds a b C) (h₀ : o.a = 0)
    (he : State.chart o 0 = launch T D) (e : Entry o a b C) (hb : factor b ≤ B)
    (hr : γ ≤ driftRate b C) : Close B γ T D := by
  refine ⟨o,h₀,he,?_⟩
  intro κ c θ ℓ P g G hg hw
  refine ⟨HorizonGap.finite e hw,?_⟩
  intro t ht
  have hh := HorizonGap.comparison hg e hw ht
  have ht' : o.T o.a = T := by rw [h₀]; exact congrFun he 0
  rw [← o.area_eq le_rfl,Real.rpow_def_of_pos (exp_pos _),log_exp,ht'] at hh
  have hv : 0 ≤ T := ht' ▸ e.late
  refine ⟨hh.1,le_trans hh.2 ?_⟩
  have hu := h.mass
  have hx : 0 ≤ factor b := by unfold HorizonGap.factor; positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
    (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (mul_nonneg (hx.trans hb) (exp_pos _).le)

theorem uniform (hk : IsCompact K) (hp : ∀ D ∈ K, 0 < D 0 ∧ 0 < D 1) :
    ∃ B > (0:ℝ), ∃ γ > (0:ℝ), ∀ T ≥ (0:ℝ),
      volume {D ∈ K | ¬Close B γ T D} ≤ ENNReal.ofReal (B*exp (-γ*T)) := by
  obtain ⟨a,b,C,h,hf⟩ := Ribbon.choose hk hp
  obtain ⟨η,hη,M,hm,he⟩ := exceptional h hk.measurableSet hf
  obtain ⟨A,ha⟩ := eventually_atTop.mp (he.and (entrance h))
  let γ := min η (driftRate b C)
  let B := max (max M (factor b)) ((volume K).toReal*exp (γ*A))
  have hb : M ≤ B := (le_max_left ..).trans (le_max_left ..)
  have hu : factor b ≤ B := (le_max_right ..).trans (le_max_left ..)
  refine ⟨B,hm.trans_le hb,γ,lt_min hη h.rate.1,fun T ht => ?_⟩
  rcases le_total T A with hl|hl
  · apply le_trans (measure_mono (show {D ∈ K | ¬Close B γ T D} ⊆ K from fun _ hz => hz.1))
    conv_lhs => rw [← ENNReal.ofReal_toReal (hk.measure_lt_top (μ := volume)).ne]
    apply ENNReal.ofReal_le_ofReal
    rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    apply le_trans _ (le_max_right ..)
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (le_min hη.le h.rate.1.le)))
      ENNReal.toReal_nonneg
  obtain ⟨hc,hs⟩ := ha T hl
  apply le_trans _ (hc.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul hb (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left ..)) ht)) (exp_pos _).le (hm.le.trans hb))))
  apply measure_mono
  rintro D ⟨hD,hD'⟩
  refine ⟨hD,fun hd => ?_⟩
  obtain ⟨o,h₀,ho⟩ := launched h (hf D hD) T
  exact hD' (close h h₀ ho (hs (hf D hD) hd h₀ ho) hu (min_le_right ..))

theorem horizon (hk : IsCompact K) (hp : ∀ D ∈ K, 0 < D 0 ∧ 0 < D 1) :
    ∃ B > (0:ℝ), ∃ γ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) 1,
      volume {D ∈ K | ¬Close B γ (-log r) D} ≤ ENNReal.ofReal (B*r^γ) := by
  obtain ⟨B,hb,γ,hγ,he⟩ := uniform hk hp
  refine ⟨B,hb,γ,hγ,fun r hr => ?_⟩
  rw [Real.rpow_def_of_pos hr.1,show log r*γ = -γ*(-log r) by ring]
  exact he _ (neg_nonneg.mpr (log_nonpos hr.1.le hr.2))

end
end Tidal.Ribbon
