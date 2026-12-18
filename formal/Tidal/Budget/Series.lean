import Tidal.Budget.Charge
import Tidal.Resolution.Edge

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open Watch (Past conditional run weight)
open scoped ENNReal Classical

variable {v : ℝ → ℝ} {s B c p : ℝ}

theorem contract (hm : Measurable v) (hp : Past 1 v)
    (hv : 2*(∫⁻ x, ENNReal.ofReal (exp (v x)) ∂phase) ≤ ENNReal.ofReal c) (n : ℕ) :
    ∫⁻ x, weight v n x ∂phase ≤ (ENNReal.ofReal c)^n := by
  induction n with
  | zero => simp [weight,run,birkhoffSum]
  | succ n ih =>
    have hd : Past n (weight v n) := fun x y hx hy he =>
      congrArg (fun t => ENNReal.ofReal (exp t)) (hp.run n _ _ hx hy he)
    have h : weight v (n+1) = fun x =>
        weight v n x * ENNReal.ofReal (exp (v (gaussMap^[n] x))) := by
      funext x
      rw [weight,run,birkhoffSum_succ,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
      rfl
    rw [h,pow_succ']
    exact (conditional hd hm.exp.ennreal_ofReal).trans (mul_le_mul' hv ih)

def bad (v : ℝ → ℝ) (r : ℝ) := ⋃ n, {x | r ≤ run v n x}

theorem bad_meas (hm : Measurable v) (r : ℝ) : MeasurableSet (bad v r) :=
  MeasurableSet.iUnion fun n => measurableSet_le measurable_const (Watch.measurable_run hm n)

private theorem maximal (hm : Measurable v) (hp : Past 1 v) (hc : c ∈ Ioo (0:ℝ) 1)
    (hv : 2*(∫⁻ x, ENNReal.ofReal (exp (v x)) ∂phase) ≤ ENNReal.ofReal c) (r : ℝ) :
    phase (bad v r) ≤ ENNReal.ofReal ((1-c)⁻¹/exp r) := by
  have hs := summable_geometric_of_lt_one hc.1.le hc.2
  have he : 0 < ENNReal.ofReal (exp r) := ENNReal.ofReal_pos.mpr (exp_pos _)
  apply (ENNReal.mul_le_mul_iff_right he.ne' ENNReal.ofReal_ne_top).mp
  refine (mul_le_mul_right (measure_iUnion_le _) _).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,mul_div_cancel₀ _ (exp_pos _).ne',
    ← tsum_geometric_of_lt_one hc.1.le hc.2,ENNReal.ofReal_tsum_of_nonneg
      (fun n => pow_nonneg hc.1.le n) hs,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hl := mul_meas_ge_le_lintegral (μ := phase)
    (Watch.measurable_run hm n).exp.ennreal_ofReal (ENNReal.ofReal (exp r))
  rw [ENNReal.ofReal_pow hc.1.le]
  exact (mul_le_mul_right (measure_mono
    (fun _ hx => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hx))) _).trans
      (hl.trans (contract hm hp hv n))

open Resolution (count_gt log_count)

theorem scale (j : ℕ) : 4 ≤ Resolution.count j := by simp [Resolution.count]

/-- A summable charge for choosing both the starting point and the
exponential moment after seeing the desired precision. -/
def tariff (i j : ℕ) := log (Resolution.count i)+2*log (log (Resolution.count i))+2*log (Resolution.count j)
abbrev costAt (j : ℕ) := charge (tilt (Resolution.count j)) (log (48*Resolution.count j))

private theorem tail (i j : ℕ) :
    gaussMeasure (gaussMap^[i] ⁻¹' bad (costAt j) (tariff i j)) ≤
      ENNReal.ofReal (48*Resolution.gauge 4 i*(1/Resolution.count j^2)) := by
  have ht := scale j
  have hp := zero_lt_one.trans (count_gt j)
  have hc : (23/24:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  rw [(measurePreserving_gaussMap.iterate _).measure_preimage
    (bad_meas (charge_meas ..) _).nullMeasurableSet]
  refine (equivalent.2 _).trans ?_
  rw [Measure.smul_apply,smul_eq_mul,← ENNReal.ofReal_ofNat (n := 2)]
  refine (mul_le_mul_right (maximal (charge_meas ..) (charge_past _ _) hc (discount ht) _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul two_pos.le,tariff,exp_add,exp_add,
    exp_log (zero_lt_one.trans (count_gt i)),
    show 2*log (log (Resolution.count i)) = log (log (Resolution.count i)^2) by rw [log_pow]; norm_num,
    show 2*log (Resolution.count j) = log (Resolution.count j^2) by rw [log_pow]; norm_num,
    exp_log (pow_pos (zero_lt_one.trans (log_count i)) _),exp_log (by positivity),Resolution.gauge,
    show (4:ℝ)/2 = (2:ℕ) by norm_num,rpow_natCast]
  congr 1
  field_simp
  norm_num

/-- Every scale, all lengths, including arbitrarily long tails of twos. -/
theorem control :
    ∀ᵐ x ∂phase, ∀ᶠ i in atTop, ∀ j, gaussMap^[i] x ∉ bad (costAt j) (tariff i j) := by
  let a := fun j => 1/Resolution.count j^2
  have ha : Summable a := (summable_nat_add_iff 4).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hs := ((Resolution.gauge_sum (p := 4) (by norm_num)).mpr (by norm_num)).mul_left 48
  let E := fun i => ⋃ j, gaussMap^[i] ⁻¹' bad (costAt j) (tariff i j)
  have he (i : ℕ) : gaussMeasure (E i) ≤ ENNReal.ofReal (48*Resolution.gauge 4 i*∑' j, a j) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (tail i)).trans_eq ?_)
    rw [← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg _ (ha.mul_left _)]
    intro j
    have hp := (Resolution.gauge_scale (p := 4) (by norm_num) i).1
    unfold a
    positivity
  apply volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
  filter_upwards [bc (hs.mul_right _) (.of_forall he)] with x hx
  filter_upwards [hx] with i hi j hj
  exact hi (mem_iUnion.mpr ⟨j,hj⟩)

end
end Tidal.Budget
