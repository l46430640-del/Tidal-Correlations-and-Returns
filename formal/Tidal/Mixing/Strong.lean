import Tidal.Mixing.Ladder

open Set Filter Topology Real
namespace Tidal.Mixing
noncomputable section
open BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! A strong counting law, even for nonmonotone moving targets. -/

open Deviation
variable {A : Targets}

theorem sampled (h : Good A) {m : ℕ → ℕ} (hm : Ladder A m) :
    ∀ᵐ p ∂invariant, Tendsto (fun j => hits A (m j) p/mean A (m j)) atTop (𝓝 1) := by
  have he (k : ℕ) : ∀ᵐ p ∂invariant, ∀ᶠ j in atTop,
      |error A (m j) p| < 1/((k:ℝ)+1)*mean A (m j) := by
    let δ := 1/((k:ℝ)+1)
    have hd : 0 < δ := by unfold δ; positivity
    let E := fun j => {p | δ*mean A (m j) ≤ |error A (m j) p|}
    have hs := (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (321/δ^2)
    have hh : ∀ᶠ j in atTop, invariant (E j) ≤ ENNReal.ofReal (321/δ^2*(1/(j:ℝ)^2)) := by
      filter_upwards [eventually_gt_atTop 0] with j hj
      exact (h.tail_bound hd (hm.pos hj)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (hm.lower j))
          (by positivity)))
    filter_upwards [bc hs hh] with p hp using hp.mono fun _ hj => lt_of_not_ge hj
  filter_upwards [ae_all_iff.mpr he] with p hp
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hd).exists
  filter_upwards [hp k,eventually_gt_atTop 0] with j hj hz
  have ht := hm.pos hz
  rw [Real.dist_eq,div_sub_one ht.ne',abs_div,abs_of_pos ht,div_lt_iff₀ ht]
  exact hj.trans (mul_lt_mul_of_pos_right hk ht)

theorem strong (h : Good A) (ha : Tendsto (mean A) atTop atTop) :
    ∀ᵐ p ∂area, Tendsto (fun n => hits A n p/mean A n) atTop (𝓝 1) := by
  obtain ⟨m,hm⟩ := ladder ha
  exact area_ac.ae_le ((sampled h hm).mono fun p hp => hm.interpolate p hp)

theorem convergent (h : Good A) (ha : Summable (fun i => invariant.real (A i))) :
    ∀ᵐ p ∂area, ∀ᶠ i in atTop, moves i i p ∉ A i := by
  apply area_ac.ae_le
  apply bc (E := event A) ha
  filter_upwards with i
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top invariant _)]
  exact ((Recurrence.preserve i).measure_preimage (h i).meas.nullMeasurableSet).le

end
end Tidal.Mixing
