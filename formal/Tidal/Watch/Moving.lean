import Tidal.Watch.Big

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! A moving interval may start exponentially far along the record.
Apply the bounded deviation theorem to the rounded values and pay
only for an exponentially small tail of the unbounded cost. -/

variable {δ c : ℝ} {N n : ℕ} {x : ℝ}

theorem run_bounds (hx : Point x) (hN : 0 < N) (n : ℕ) :
    run (grid N) n x ≤ sum x n+n*(1/(N:ℝ)) ∧
    sum x n ≤ run (grid N) n x+4*run (high N) n x := by
  unfold run sum birkhoffSum
  constructor
  · simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range n) (fun i _ => grid_upper (hx.iter i) hN)
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum] using
    Finset.sum_le_sum (s := Finset.range n) (fun i _ => grid_error (hx.iter i) hN)

theorem cost_meas : Measurable cost := measurable_const.mul measurable_id.log

theorem cost_exp (hd : 0 < δ) :
    ∃ c > 0, ∀ᶠ n in atTop, phase (extreme cost h δ n) ≤ ENNReal.ofReal (2*exp (-c*n)) := by
  have hp : 0 < δ/4 := by positivity
  have hc : 0 < δ/32 := by positivity
  obtain ⟨N,hN,h1,h2,h3⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat 1).eventually_le_const hp).and
      ((Metric.tendsto_nhds.mp grid_limit _ hp).and (small_excess (half_pos hc))))).exists
  rw [Real.dist_eq] at h2
  obtain ⟨b,hb,hf⟩ := grid_exponential hN hp
  let c := min b (δ/32)
  refine ⟨c,lt_min hb hc,?_⟩
  filter_upwards [hf] with n hn
  have hm : phase (extreme cost h δ n) ≤
      phase (extreme (grid N) (avg N) (δ/4) n ∪ {x | 2*(δ/32)*n ≤ run (high N) n x}) := by
    apply measure_mono_ae
    filter_upwards [point_ae] with x hx hh
    by_contra h'
    obtain ⟨ha,ht⟩ := not_or.mp h'
    have hu : |run (grid N) n x-avg N*n| ≤ δ/4*n := le_of_not_gt ha
    have hv : run (high N) n x < 2*(δ/32)*n := lt_of_not_ge ht
    have hh' : δ*n < |sum x n-h*n| := hh
    obtain ⟨hl,hr⟩ := run_bounds hx hN n
    have ht0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    rw [abs_le] at hu
    rw [abs_lt] at h2
    apply hh'.not_ge
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left h1 ht0,
      mul_le_mul_of_nonneg_right h2.1.le ht0,mul_le_mul_of_nonneg_right h2.2.le ht0,
      mul_nonneg hp.le ht0]
  have hi := large_run hc (mhigh N) (past_high N) (high_nonneg N) h3 n
  refine (hm.trans (measure_union_le ..)).trans ((add_le_add hn hi).trans ?_)
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,two_mul]
  apply ENNReal.ofReal_le_ofReal
  have h1 : c ≤ b := min_le_left ..
  have h2 : c ≤ δ/32 := min_le_right ..
  gcongr

theorem moving_at (hd : 0 < δ) :
    ∃ B > 0, ∀ᵐ x ∂phase, ∀ᶠ n : ℕ in atTop, ∀ a : ℕ,
      B*log (size a) ≤ n → |sum (gaussMap^[a] x) n-h*n| ≤ δ*n := by
  obtain ⟨c,hc,he⟩ := cost_exp hd
  let M := fun n : ℕ => ⌊exp (c/2*n)⌋₊
  let V := fun n => ⋃ a ∈ Finset.range (M n), gaussMap^[a] ⁻¹' extreme cost h δ n
  have hb : ∀ᶠ n in atTop, gaussMeasure (V n) ≤ ENNReal.ofReal (4*exp (-(c/2)*n)) := by
    filter_upwards [he] with n hn
    have h1 : gaussMeasure (extreme cost h δ n) ≤ ENNReal.ofReal (4*exp (-c*n)) := by
      refine (equivalent.2 _).trans ?_
      rw [Measure.smul_apply,smul_eq_mul,show (4:ℝ) = 2*2 by norm_num,mul_assoc,
        ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
      exact mul_le_mul_right hn _
    have h2 (a : ℕ) : gaussMeasure (gaussMap^[a] ⁻¹' extreme cost h δ n) ≤
        ENNReal.ofReal (4*exp (-c*n)) := by
      rwa [(measurePreserving_gaussMap.iterate _).measure_preimage
        (extreme_meas cost_meas h δ n).nullMeasurableSet]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (fun a _ => h2 a)).trans ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right (show (M n:ℝ) ≤ exp (c/2*n) from
      Nat.floor_le (exp_pos _).le) (by positivity : (0:ℝ) ≤ 4*exp (-c*n))).trans_eq ?_
    rw [mul_left_comm,← exp_add]
    congr 2
    ring
  refine ⟨2/c,by positivity,volume_restrict_absolutelyContinuous_gaussMeasure.ae_le ?_⟩
  filter_upwards [bc ((exp_summable (half_pos hc)).mul_left 4) hb] with x hx
  filter_upwards [hx] with n hn a ha
  have hu : size a ≤ exp (c/2*n) := by
    apply (log_le_iff_le_exp (size_pos _)).mp
    rw [div_mul_eq_mul_div,div_le_iff₀ hc] at ha
    linarith
  have hi : a < M n := by
    have hf := Nat.lt_floor_add_one (exp (c/2*n))
    unfold size at hu
    have : (a:ℝ) < M n := by unfold M; linarith
    exact_mod_cast this
  exact le_of_not_gt fun hf => hn (mem_iUnion₂.mpr ⟨a,Finset.mem_range.mpr hi,hf⟩)

theorem sum_mono (hx : Point x) : Monotone (sum x) := by
  intro i j hij
  unfold sum birkhoffSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
    (fun k _ _ => cost_nonneg (hx.iter k))

def Calm (C : ℝ) (x : ℝ) := ∀ a n : ℕ,
  2*log (Q x (a+n))-2*log (Q x a) ≤ C*(n+log (size a))

end
end Tidal.Watch
