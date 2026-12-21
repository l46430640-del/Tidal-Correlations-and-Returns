import Tidal.LongCurve.Typical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongCurve
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave Ribbon
open scoped ENNReal
variable {C M B L δ η T t s u R a b ε r : ℝ} {x : State} {v z U D : Datum} {K : Set Datum}
  {k m : ℕ} {o : Orbit}
variable {S : Set (Datum × ℝ)}

def penalty (k : ℕ) (S : Set (Datum × ℝ)) :=
  S.indicator (fun z => ENNReal.ofReal (z.2^k)⁻¹)

theorem weighted (hS : MeasurableSet S) (k : ℕ) : Measurable (penalty k S) := by
  unfold penalty
  exact Measurable.indicator (by fun_prop) hS

theorem amount (hS : MeasurableSet S) (k : ℕ) (ε : ℝ) :
    ∫⁻ v, penalty k S (v,ε) = ENNReal.ofReal (ε^k)⁻¹ * volume {v | (v,ε) ∈ S} := by
  rw [← lintegral_indicator_const (show MeasurableSet {v | (v,ε) ∈ S} from
    (measurable_id.prodMk measurable_const) hS)]
  apply lintegral_congr
  intro v
  by_cases h : (v,ε) ∈ S <;> simp [penalty,Set.indicator,h]

theorem finite (hS : MeasurableSet S) (h : ∀ ε ∈ Ioo 0 R,
    volume {v | (v,ε) ∈ S} ≤ ENNReal.ofReal (B*ε^k)) :
    ∀ᵐ v ∂volume, (∫⁻ ε in Ioo 0 R, penalty k S (v,ε)) < ∞ := by
  apply ae_lt_top (weighted hS k).lintegral_prod_right'
  rw [← lintegral_prod _ (weighted hS k).aemeasurable,lintegral_prod_symm' _ (weighted hS k)]
  apply ne_of_lt
  apply lt_of_le_of_lt (b := ∫⁻ _ in Ioo 0 R, ENNReal.ofReal B)
  · apply setLIntegral_mono' measurableSet_Ioo
    intro ε he
    have ht := he.1
    rw [amount hS]
    refine le_trans (mul_le_mul_right (h _ he) _) ?_
    rw [← ENNReal.ofReal_mul (by positivity),mul_comm B,inv_mul_cancel_left₀ (by positivity)]
  rw [setLIntegral_const,Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem tail_bound (hS : MeasurableSet S) (ht : t ≤ R) (hh : 0 < t) (v : Datum) (k : ℕ) :
    volume {ε ∈ Ioo 0 t | (v,ε) ∈ S} ≤ ENNReal.ofReal (t^k)*
      ∫⁻ ε in Ioo 0 R, penalty k S (v,ε) := by
  have hf : Measurable (fun ε => penalty k S (v,ε)) :=
    (weighted hS k).comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ hf]
  let V := {ε ∈ Ioo 0 t | (v,ε) ∈ S}
  have hv : MeasurableSet V := measurableSet_Ioo.inter ((measurable_const.prodMk measurable_id) hS)
  conv_lhs => rw [← one_mul (volume V),← setLIntegral_const]
  apply le_trans _ (lintegral_mono_set (show V ⊆ Ioo 0 R from fun _ hz =>
    ⟨hz.1.1,hz.1.2.trans_le ht⟩))
  apply setLIntegral_mono' hv
  intro ε he
  have hu := he.1.1
  rw [penalty,indicator_of_mem he.2,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  change 1 ≤ t^k * (ε^k)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  exact pow_le_pow_left₀ hu.le he.1.2.le _

end
end Tidal.LongCurve
