import Tidal.LongCurve.Typical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongCurve
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave Ribbon
open scoped ENNReal
variable {C M B L δ η T t s u R a b ε r : ℝ} {x : State} {v z U D : Datum} {K : Set Datum}
  {k m : ℕ} {o : Orbit}

def loss (K : Set Datum) (D : Datum) (δ M : ℝ) :=
  {z : Datum × ℝ | param D z.1 z.2 ∈ misses K δ (time M z.2)}

theorem measurable_loss (D : Datum) (δ M : ℝ) (hk : MeasurableSet K) :
    MeasurableSet (loss K D δ M) := by
  have hv : Measurable (fun z : Datum × ℝ => param D z.1 z.2) := by
    unfold param
    fun_prop
  have ht : Measurable (fun z : Datum × ℝ => time M z.2) := by
    unfold time
    fun_prop
  exact (hv hk).inter ((launch_measurable.comp (ht.prodMk hv))
    (closed_balanced δ).isOpen_compl.measurableSet)

theorem dilate (he : 0 < ε) (K : Set Datum) (D : Datum) :
    volume {v | param D v ε ∈ K} = ENNReal.ofReal (ε^3)⁻¹ * volume K := by
  change volume ((ε • ·) ⁻¹' ((D+·) ⁻¹' K)) = _
  rw [Measure.addHaar_preimage_smul volume he.ne',measure_preimage_add]
  simp [Datum,abs_of_pos he]

theorem power (he : ε ∈ Ioo (0:ℝ) 1) (hm : (k:ℝ) + 3 ≤ η*M) :
    exp (-η*time M ε) ≤ ε^(k+3) := by
  rw [← exp_log he.1]
  rw [← exp_nat_mul, time, log_exp,exp_le_exp]
  push_cast
  have hh := mul_le_mul_of_nonpos_right hm (log_nonpos he.1.le he.2.le)
  linarith only [hh]

theorem direction (he : ε ∈ Ioo (0:ℝ) 1) (hm : (k:ℝ)+3 ≤ η*M) (D : Datum)
    (hb : 0 < B)
    (hh : volume (misses K δ (time M ε)) ≤ ENNReal.ofReal (B*exp (-η*time M ε))) :
    volume {v | (v,ε) ∈ loss K D δ M} ≤ ENNReal.ofReal (B*ε^k) := by
  have ht := he.1
  change volume {v | param D v ε ∈ misses K δ (time M ε)} ≤ _
  rw [dilate ht]
  apply le_trans (mul_le_mul_right hh _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_le_iff₀ (by positivity)]
  have hd := mul_le_mul_of_nonneg_left (power he hm) hb.le
  rw [pow_add] at hd
  linarith only [hd]

theorem time_top (hm : 0 < M) : Tendsto (time M) (𝓝[>] 0) atTop :=
  tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (neg_neg_of_pos hm)

end
end Tidal.LongCurve
