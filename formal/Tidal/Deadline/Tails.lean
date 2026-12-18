import Tidal.Deadline.Sites
import Tidal.Budget.Series

open Set Filter Topology Real MeasureTheory
namespace Tidal.Deadline
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Budget
open Watch (Past run weight)

variable {v : ℝ → ℝ} {s H : ℝ}

def risk (s : ℝ) (v : ℝ → ℝ) (H : ℝ) :=
  ⋃ n, {x | gaussMap^[n] x ∈ guards (exp ((run v n x - H)/(2*s)))}

private theorem toll (hs : 0 < s) (ht : 2*s ≤ 1) (a : ℝ) :
    phase (guards (exp (a/(2*s)))) ≤ ENNReal.ofReal (32*exp a) := by
  by_cases ha : 0 ≤ a
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.one_le_exp ha])
  have hl : a/(2*s) ≤ a := (div_le_iff₀ (by positivity)).mpr (by
    linarith [mul_le_mul_of_nonpos_left ht (le_of_not_ge ha)])
  apply (guards_width (exp_pos _) (exp_le_one_iff.mpr (hl.trans (le_of_not_ge ha)))).trans
  exact ENNReal.ofReal_le_ofReal (by gcongr)

private theorem expense (hs : 0 < s) (ht : 2*s ≤ 1) (hp : Past 1 v)
    (H : ℝ) (n : ℕ) :
    phase {x | gaussMap^[n] x ∈ guards (exp ((run v n x - H)/(2*s)))} ≤
      ENNReal.ofReal (64*exp (-H)) * ∫⁻ x, weight v n x ∂phase := by
  let E := {x | gaussMap^[n] x ∈ guards (exp ((run v n x - H)/(2*s)))}
  have h : E ≤ᵐ[phase] ⋃ w : GaussWords n, E ∩ gaussCylinder w.val := by
    filter_upwards [Watch.cylinders n] with x hx he
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨w,he,hw⟩
  refine (measure_mono_ae h).trans ((measure_iUnion_le _).trans ?_)
  rw [Watch.split_lintegral _ n,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  let μ := phase.restrict (gaussCylinder w.val)
  obtain ⟨a,ha⟩ := (hp.run n).const w
  let r := exp ((a-H)/(2*s))
  have hw : weight v n =ᵐ[μ] fun _ => ENNReal.ofReal (exp a) :=
    ha.mono fun x hx => congrArg (fun u => ENNReal.ofReal (exp u)) hx
  have hu : E ≤ᵐ[μ] gaussMap^[n] ⁻¹' guards r := by
    filter_upwards [ha] with x hx he
    change gaussMap^[n] x ∈ guards (exp ((run v n x-H)/(2*s))) at he
    rw [hx] at he
    exact he
  rw [← Measure.restrict_apply' (measurableSet_gaussCylinder _),
    lintegral_congr_ae hw,lintegral_const,Measure.restrict_apply_univ]
  refine (measure_mono_ae hu).trans ?_
  rw [← Measure.map_apply (measurable_gaussMap.iterate _) (guards_meas _)]
  refine (on_cylinder w _).trans ?_
  rw [Measure.smul_apply,smul_eq_mul]
  refine (mul_le_mul_right (toll hs ht (a-H)) _).trans_eq ?_
  rw [sub_eq_add_neg,exp_add,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 32),
    ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64)]
  norm_num
  ring

/-- Pay for the stopping cut and the inflation of its whole prefix
together. There is no charge for a fixed number of extra digits. -/
theorem tail {t : ℝ} (ht : 4 ≤ t) (H : ℝ) :
    phase (risk (tilt t) (charge (tilt t) (log (48*t))) H) ≤
      ENNReal.ofReal (1536*exp (-H)) := by
  have hs := tilt_bounds ht
  have hc : (23/24:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hg := summable_geometric_of_lt_one hc.1.le hc.2
  have he : 1536*exp (-H) = 64*exp (-H) * (1-23/24)⁻¹ := by ring
  rw [he,ENNReal.ofReal_mul (by positivity),← tsum_geometric_of_lt_one hc.1.le hc.2,
    ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hc.1.le n) hg,← ENNReal.tsum_mul_left]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_)
  rw [ENNReal.ofReal_pow hc.1.le]
  exact (expense (by linarith [hs.1]) hs.2.le (charge_past _ _) H n).trans
    (mul_le_mul_right (contract (charge_meas ..) (charge_past _ _) (discount ht) n) _)

end
end Tidal.Deadline
