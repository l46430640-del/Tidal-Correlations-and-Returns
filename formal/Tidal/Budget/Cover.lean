import Tidal.Budget.Series

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open Resolution (log_count)

/-- One exhaustion suffices for all scales, including moving scales. -/
def Margin (S : Set ℝ) :=
  ∀ᶠ i in atTop, ∀ x ∈ S, ∀ j, gaussMap^[i] x ∉ bad (costAt j) (tariff i j)

theorem cover :
    ∃ U : ℕ → Set ℝ, (∀ j, MeasurableSet (U j)) ∧
      (∀ j, Margin (U j)) ∧ ∀ᵐ x ∂phase, ∃ j, x ∈ U j := by
  let E := fun n => ⋂ i ≥ n, ⋂ j, gaussMap^[i] ⁻¹' (bad (costAt j) (tariff i j))ᶜ
  refine ⟨E,fun n => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun j => (measurable_gaussMap.iterate i)
      (bad_meas (charge_meas ..) _).compl,fun n => ?_,?_⟩
  · filter_upwards [eventually_ge_atTop n] with i hi x hx j
    exact mem_iInter.mp (mem_iInter₂.mp hx i hi) j
  filter_upwards [control] with x hx
  obtain ⟨n,hn⟩ := eventually_atTop.mp hx
  exact ⟨n,mem_iInter₂.mpr fun i hi => mem_iInter.mpr (hn i hi)⟩

/-- Stride is the ceiling of log(m)/t. All t are integers at least four. -/
def price (t : ℝ) := 2+256*(log t/t)

theorem price_limit : Tendsto price atTop (𝓝 2) := by
  unfold price
  simpa only [mul_zero,add_zero,id_eq] using
    ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 256).const_add 2)

theorem choose_scale {p : ℝ} (hp : 2 < p) : ∃ j, price (Resolution.count j) ≤ p := by
  have h : Tendsto Resolution.count atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  exact ((price_limit.comp h).eventually_le_const hp).exists

end
end Tidal.Budget
